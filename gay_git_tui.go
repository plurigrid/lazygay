// Package lazygay implements Gay-Git: a color-aware git TUI with SPI verification.
//
// Gay-Git visualizes git DAGs using the 3-coloring constraint from Gay.jl:
//   🔴 Color 0 (-): Verified   - Commits that have passed all checks
//   🟡 Color 1 (_): Proposed   - Commits awaiting review/merge
//   🔵 Color 2 (+): Speculative - Experimental commits
//
// The DAG must satisfy the constraint that no two adjacent commits share a color.
// This is enforced using XOR fingerprints for deterministic color assignment.
package main

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"time"

	"github.com/charmbracelet/bubbles/help"
	"github.com/charmbracelet/bubbles/key"
	"github.com/charmbracelet/bubbles/viewport"
	tea "github.com/charmbracelet/bubbletea"
	"github.com/charmbracelet/lipgloss"
)

// ════════════════════════════════════════════════════════════════════════════
// SPI CORE - SplitMix64 PRNG (from gay-go)
// ════════════════════════════════════════════════════════════════════════════

const (
	GaySeed uint64 = 0x6761795f636f6c6f // "gay_colo" as bytes
	Golden  uint64 = 0x9e3779b97f4a7c15
	Mix1    uint64 = 0xbf58476d1ce4e5b9
	Mix2    uint64 = 0x94d049bb133111eb
)

type SplitMix64 struct {
	state uint64
}

func NewSplitMix64(seed uint64) *SplitMix64 {
	return &SplitMix64{state: seed}
}

func (rng *SplitMix64) NextU64() uint64 {
	rng.state += Golden
	z := rng.state
	z = (z ^ (z >> 30)) * Mix1
	z = (z ^ (z >> 27)) * Mix2
	return z ^ (z >> 31)
}

func (rng *SplitMix64) NextF64() float64 {
	val := rng.NextU64()
	return float64(val>>11) / float64(1<<53)
}

func (rng *SplitMix64) Split() *SplitMix64 {
	v1 := rng.NextU64()
	v2 := rng.NextU64()
	return NewSplitMix64(v1 ^ v2)
}

// ════════════════════════════════════════════════════════════════════════════
// GAY INTERLEAVER - Checkerboard/XOR lattice for parallel streams
// ════════════════════════════════════════════════════════════════════════════

type GayInterleaver struct {
	Streams      []*SplitMix64
	CurrentPhase int
	Step         uint64
}

func NewGayInterleaver(seed uint64, n int) *GayInterleaver {
	streams := make([]*SplitMix64, n)
	for i := 0; i < n; i++ {
		streamSeed := seed ^ (uint64(i) * Golden)
		streams[i] = NewSplitMix64(streamSeed)
	}
	return &GayInterleaver{
		Streams:      streams,
		CurrentPhase: 0,
		Step:         0,
	}
}

func (il *GayInterleaver) NextColor() (l, c, h float64, phase int, step uint64) {
	phase = il.CurrentPhase
	rng := il.Streams[phase]
	h = rng.NextF64() * 360.0
	c = 60 + rng.NextF64()*40
	l = 50 + rng.NextF64()*30
	il.CurrentPhase = (il.CurrentPhase + 1) % len(il.Streams)
	if il.CurrentPhase == 0 {
		il.Step++
	}
	step = il.Step
	return
}

func (il *GayInterleaver) XORColor(i, j int) (l, c, h float64) {
	parity := (i ^ j) & 1
	idx := parity % len(il.Streams)
	rng := il.Streams[idx]
	h = rng.NextF64() * 360.0
	c = 60 + rng.NextF64()*40
	l = 50 + rng.NextF64()*30
	return
}

func (il *GayInterleaver) StreamRNG(n int) *SplitMix64 {
	idx := n % len(il.Streams)
	return il.Streams[idx].Split()
}

// ════════════════════════════════════════════════════════════════════════════
// GRADIENT FLOW - Enzyme-style autodiff
// ════════════════════════════════════════════════════════════════════════════

type GradientFlow struct {
	Index      uint64
	GradIdx    float64
	GradSeed   float64
	Sigma      int
	Polarities [3]uint64
	Combined   uint64
	GF3        int
}

const (
	TwistMinus   uint64 = 0x2d2d2d2d2d2d2d2d
	TwistErgodic uint64 = 0x5f5f5f5f5f5f5f5f
	TwistPlus    uint64 = 0x2b2b2b2b2b2b2b2b
)

func sm64(z uint64) uint64 {
	z = (z ^ (z >> 30)) * Mix1
	z = (z ^ (z >> 27)) * Mix2
	return z ^ (z >> 31)
}

func forwardColor(seed, idx uint64) float64 {
	s := seed + idx*Golden
	h := math.Sin(float64(sm64(s)%1000000)/1000000.0*2*math.Pi)*180.0 + 180.0
	sat := 0.5 + math.Cos(float64(sm64(s+1)%1000000)/1000000.0*math.Pi)*0.25
	l := 0.4 + math.Sin(float64(sm64(s+2)%1000000)/1000000.0*math.Pi)*0.2
	return h + sat*100.0 + l*50.0
}

func ComputeGradient(seed, idx uint64) GradientFlow {
	gradIdx := (forwardColor(seed, idx+1) - forwardColor(seed, idx-1)) / 2.0
	gradSeed := (forwardColor(seed+1, idx) - forwardColor(seed-1, idx)) / 2.0

	var sigma int
	if (gradIdx > 0) == (gradSeed > 0) {
		sigma = 1
	} else if (gradIdx < 0) == (gradSeed < 0) {
		sigma = -1
	} else {
		sigma = 0
	}

	twists := [3]uint64{TwistMinus, TwistErgodic, TwistPlus}
	var polarities [3]uint64
	for i, twist := range twists {
		polarities[i] = sm64((seed ^ twist) + idx*Golden)
	}
	combined := polarities[0] ^ polarities[1] ^ polarities[2]
	gf3 := int(sm64(combined) % 3)

	return GradientFlow{
		Index:      idx,
		GradIdx:    gradIdx,
		GradSeed:   gradSeed,
		Sigma:      sigma,
		Polarities: polarities,
		Combined:   combined,
		GF3:        gf3,
	}
}

func (g GradientFlow) GF3Name() string {
	switch g.GF3 {
	case 0:
		return "MINUS"
	case 1:
		return "ERGODIC"
	case 2:
		return "PLUS"
	}
	return "?"
}

func (g GradientFlow) SigmaSymbol() string {
	switch g.Sigma {
	case 1:
		return "+1"
	case -1:
		return "-1"
	}
	return "0"
}

// ════════════════════════════════════════════════════════════════════════════
// GAY-GIT COLOR SYSTEM
// ════════════════════════════════════════════════════════════════════════════

type CommitColor int

const (
	Verified    CommitColor = 0
	Proposed    CommitColor = 1
	Speculative CommitColor = 2
)

func (c CommitColor) Symbol() string {
	switch c {
	case Verified:
		return "─"
	case Proposed:
		return "_"
	case Speculative:
		return "+"
	}
	return "?"
}

func (c CommitColor) Emoji() string {
	switch c {
	case Verified:
		return "🔴"
	case Proposed:
		return "🟡"
	case Speculative:
		return "🔵"
	}
	return "⚪"
}

func (c CommitColor) Name() string {
	switch c {
	case Verified:
		return "Verified"
	case Proposed:
		return "Proposed"
	case Speculative:
		return "Speculative"
	}
	return "Unknown"
}

func (c CommitColor) LCHColor(seed uint64) (l, ch, h float64) {
	rng := NewSplitMix64(seed ^ uint64(c)*Golden)
	l = 50 + rng.NextF64()*30
	ch = 60 + rng.NextF64()*40
	h = float64(c)*120 + rng.NextF64()*60
	return
}

// ════════════════════════════════════════════════════════════════════════════
// GIT REPOSITORY - Real Git Integration
// ════════════════════════════════════════════════════════════════════════════

type GitRepo struct {
	Path       string
	IsValid    bool
	mu         sync.RWMutex
	commitCache map[string]*CommitDetail
}

type CommitDetail struct {
	Hash        string
	Author      string
	AuthorEmail string
	Date        time.Time
	Subject     string
	Body        string
	Files       []string
	Diff        string
	loaded      bool
}

func NewGitRepo(path string) (*GitRepo, error) {
	if path == "" {
		cwd, err := os.Getwd()
		if err != nil {
			return nil, err
		}
		path = cwd
	}

	gitDir := filepath.Join(path, ".git")
	if _, err := os.Stat(gitDir); os.IsNotExist(err) {
		path = findGitRoot(path)
		if path == "" {
			return nil, fmt.Errorf("not a git repository")
		}
	}

	return &GitRepo{
		Path:        path,
		IsValid:     true,
		commitCache: make(map[string]*CommitDetail),
	}, nil
}

func findGitRoot(path string) string {
	for {
		gitDir := filepath.Join(path, ".git")
		if _, err := os.Stat(gitDir); err == nil {
			return path
		}
		parent := filepath.Dir(path)
		if parent == path {
			return ""
		}
		path = parent
	}
}

func (gr *GitRepo) runGit(args ...string) (string, error) {
	cmd := exec.Command("git", args...)
	cmd.Dir = gr.Path
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		return "", fmt.Errorf("%s: %s", err, stderr.String())
	}
	return stdout.String(), nil
}

func (gr *GitRepo) GetDAGLog(limit int) (string, error) {
	return gr.runGit("log", "--oneline", "--graph", "--all",
		"--decorate", "--color=always", fmt.Sprintf("-n%d", limit))
}

func (gr *GitRepo) GetCommits(limit int) ([]*Commit, error) {
	format := "%H%x00%h%x00%s%x00%an%x00%at%x00%P"
	output, err := gr.runGit("log", "--all", fmt.Sprintf("--format=%s", format),
		fmt.Sprintf("-n%d", limit))
	if err != nil {
		return nil, err
	}

	var commits []*Commit
	scanner := bufio.NewScanner(strings.NewReader(output))
	for scanner.Scan() {
		line := scanner.Text()
		if line == "" {
			continue
		}
		parts := strings.Split(line, "\x00")
		if len(parts) < 6 {
			continue
		}

		var timestamp int64
		fmt.Sscanf(parts[4], "%d", &timestamp)

		parents := []string{}
		if parts[5] != "" {
			parents = strings.Fields(parts[5])
		}

		commit := &Commit{
			Hash:      parts[0],
			ShortHash: parts[1],
			Message:   parts[2],
			Author:    parts[3],
			Timestamp: timestamp,
			Parents:   parents,
		}
		commits = append(commits, commit)
	}
	return commits, nil
}

func (gr *GitRepo) GetCommitDetail(hash string) (*CommitDetail, error) {
	gr.mu.RLock()
	if detail, ok := gr.commitCache[hash]; ok && detail.loaded {
		gr.mu.RUnlock()
		return detail, nil
	}
	gr.mu.RUnlock()

	format := "%H%n%an%n%ae%n%aI%n%s%n%b"
	output, err := gr.runGit("show", "--format="+format, "--name-only", "--no-patch", hash)
	if err != nil {
		return nil, err
	}

	lines := strings.Split(output, "\n")
	if len(lines) < 5 {
		return nil, fmt.Errorf("invalid commit format")
	}

	date, _ := time.Parse(time.RFC3339, lines[3])

	detail := &CommitDetail{
		Hash:        lines[0],
		Author:      lines[1],
		AuthorEmail: lines[2],
		Date:        date,
		Subject:     lines[4],
		Body:        strings.Join(lines[5:], "\n"),
		loaded:      true,
	}

	filesOutput, _ := gr.runGit("show", "--name-only", "--format=", hash)
	detail.Files = strings.Fields(filesOutput)

	gr.mu.Lock()
	gr.commitCache[hash] = detail
	gr.mu.Unlock()

	return detail, nil
}

func (gr *GitRepo) GetDiff(hash string) (string, error) {
	return gr.runGit("show", "--color=always", "--stat", "--patch", hash)
}

func (gr *GitRepo) GetFileDiff(hash, file string) (string, error) {
	return gr.runGit("show", "--color=always", hash, "--", file)
}

func (gr *GitRepo) GetBranches() ([]string, error) {
	output, err := gr.runGit("branch", "-a", "--format=%(refname:short)")
	if err != nil {
		return nil, err
	}
	return strings.Fields(output), nil
}

func (gr *GitRepo) GetCurrentBranch() (string, error) {
	output, err := gr.runGit("branch", "--show-current")
	if err != nil {
		return "", err
	}
	return strings.TrimSpace(output), nil
}

func (gr *GitRepo) GetStatus() (string, error) {
	return gr.runGit("status", "--short")
}

type CommitDetailResult struct {
	Hash   string
	Detail *CommitDetail
	Err    error
}

func (gr *GitRepo) LoadCommitDetailsParallel(hashes []string, workers int) <-chan CommitDetailResult {
	results := make(chan CommitDetailResult, len(hashes))
	jobs := make(chan string, len(hashes))

	var wg sync.WaitGroup
	for i := 0; i < workers; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for hash := range jobs {
				detail, err := gr.GetCommitDetail(hash)
				results <- CommitDetailResult{Hash: hash, Detail: detail, Err: err}
			}
		}()
	}

	go func() {
		for _, hash := range hashes {
			jobs <- hash
		}
		close(jobs)
	}()

	go func() {
		wg.Wait()
		close(results)
	}()

	return results
}

// ════════════════════════════════════════════════════════════════════════════
// FILE WATCHER - Auto-refresh on .git changes
// ════════════════════════════════════════════════════════════════════════════

type gitChangeMsg struct{}

func watchGitDir(path string) tea.Cmd {
	return func() tea.Msg {
		gitDir := filepath.Join(path, ".git")
		
		getModTime := func() time.Time {
			var latest time.Time
			watchPaths := []string{
				filepath.Join(gitDir, "HEAD"),
				filepath.Join(gitDir, "index"),
				filepath.Join(gitDir, "refs"),
				filepath.Join(gitDir, "objects"),
			}
			for _, p := range watchPaths {
				if info, err := os.Stat(p); err == nil {
					if info.ModTime().After(latest) {
						latest = info.ModTime()
					}
				}
			}
			return latest
		}

		lastMod := getModTime()
		for {
			time.Sleep(500 * time.Millisecond)
			current := getModTime()
			if current.After(lastMod) {
				lastMod = current
				return gitChangeMsg{}
			}
		}
	}
}

// ════════════════════════════════════════════════════════════════════════════
// FILE OCCUPANCY TRACKING (Pigeonhole Guarantee)
// ════════════════════════════════════════════════════════════════════════════

type FileOccupancy struct {
	Path    string
	Colors  [3]int
	Commits [3][]string
}

func NewFileOccupancy(path string) *FileOccupancy {
	return &FileOccupancy{
		Path:    path,
		Commits: [3][]string{{}, {}, {}},
	}
}

func (fo *FileOccupancy) AddCommit(hash string, color CommitColor) {
	fo.Colors[color]++
	fo.Commits[color] = append(fo.Commits[color], hash)
}

func (fo *FileOccupancy) OccupiedColors() int {
	count := 0
	for _, c := range fo.Colors {
		if c > 0 {
			count++
		}
	}
	return count
}

func (fo *FileOccupancy) IsSaturated() bool {
	return fo.OccupiedColors() == 3
}

func (fo *FileOccupancy) CanAccept(newColor CommitColor) bool {
	if fo.Colors[newColor] > 0 {
		return true
	}
	return fo.OccupiedColors() < 2
}

type WarningLevel int

const (
	Safe     WarningLevel = iota
	Caution
	Conflict
)

func (fo *FileOccupancy) WarningLevel() WarningLevel {
	switch fo.OccupiedColors() {
	case 1:
		return Safe
	case 2:
		return Caution
	default:
		return Conflict
	}
}

func (fo *FileOccupancy) ConflictingPairs() [][2]string {
	if !fo.IsSaturated() {
		return nil
	}
	var pairs [][2]string
	for i := 0; i < 3; i++ {
		for j := i + 1; j < 3; j++ {
			for _, c1 := range fo.Commits[i] {
				for _, c2 := range fo.Commits[j] {
					pairs = append(pairs, [2]string{c1, c2})
				}
			}
		}
	}
	return pairs
}

type RepoOccupancy struct {
	Files map[string]*FileOccupancy
}

func NewRepoOccupancy() *RepoOccupancy {
	return &RepoOccupancy{Files: make(map[string]*FileOccupancy)}
}

func (ro *RepoOccupancy) Register(hash string, color CommitColor, paths []string) {
	for _, p := range paths {
		if ro.Files[p] == nil {
			ro.Files[p] = NewFileOccupancy(p)
		}
		ro.Files[p].AddCommit(hash, color)
	}
}

func (ro *RepoOccupancy) GuaranteeNoConflict() bool {
	for _, fo := range ro.Files {
		if fo.IsSaturated() {
			return false
		}
	}
	return true
}

func (ro *RepoOccupancy) SaturatedFiles() []*FileOccupancy {
	var result []*FileOccupancy
	for _, fo := range ro.Files {
		if fo.IsSaturated() {
			result = append(result, fo)
		}
	}
	return result
}

func (ro *RepoOccupancy) PredictConflicts(pending []*Commit) []string {
	sim := NewRepoOccupancy()
	for p, fo := range ro.Files {
		sim.Files[p] = &FileOccupancy{
			Path:   fo.Path,
			Colors: fo.Colors,
		}
	}

	var warnings []string
	for _, c := range pending {
		for _, path := range c.TouchedFiles {
			if sim.Files[path] == nil {
				sim.Files[path] = NewFileOccupancy(path)
			}
			if !sim.Files[path].CanAccept(c.Color) {
				warnings = append(warnings,
					fmt.Sprintf("⚠ Commit %s will saturate %s", c.ShortHash, path))
			}
			sim.Files[path].AddCommit(c.Hash, c.Color)
		}
	}
	return warnings
}

// ════════════════════════════════════════════════════════════════════════════
// 3-COLOR CONSTRAINT (Graph Coloring Guarantee)
// ════════════════════════════════════════════════════════════════════════════

type ColorConstraint struct {
	violations int
}

func (cc *ColorConstraint) ValidateDAG(dag *DAG) []string {
	var violations []string
	cc.violations = 0

	for _, commit := range dag.Commits {
		for _, parentHash := range commit.Parents {
			if parent, ok := dag.CommitByHash[parentHash]; ok {
				if parent.Color == commit.Color {
					cc.violations++
					violations = append(violations,
						fmt.Sprintf("%s(%s) ←→ %s(%s)",
							commit.ShortHash, commit.Color.Symbol(),
							parent.ShortHash, parent.Color.Symbol()))
				}
			}
		}
	}
	return violations
}

func (cc *ColorConstraint) CanRecolor(commit *Commit, dag *DAG) []CommitColor {
	forbidden := make(map[CommitColor]bool)

	for _, ph := range commit.Parents {
		if parent, ok := dag.CommitByHash[ph]; ok {
			forbidden[parent.Color] = true
		}
	}

	for _, c := range dag.Commits {
		for _, ph := range c.Parents {
			if ph == commit.Hash {
				forbidden[c.Color] = true
			}
		}
	}

	var valid []CommitColor
	for _, color := range []CommitColor{Verified, Proposed, Speculative} {
		if !forbidden[color] {
			valid = append(valid, color)
		}
	}
	return valid
}

func GuaranteeMergeable(a, b *Commit, ro *RepoOccupancy) bool {
	if a.Color == b.Color {
		return true
	}

	aFiles := make(map[string]bool)
	for _, f := range a.TouchedFiles {
		aFiles[f] = true
	}

	for _, f := range b.TouchedFiles {
		if aFiles[f] {
			if fo := ro.Files[f]; fo != nil && fo.IsSaturated() {
				return false
			}
		}
	}
	return true
}

// ════════════════════════════════════════════════════════════════════════════
// COMMIT STRUCTURE
// ════════════════════════════════════════════════════════════════════════════

type Commit struct {
	Hash         string
	ShortHash    string
	Message      string
	Author       string
	Timestamp    int64
	Parents      []string
	Color        CommitColor
	Fingerprint  uint64
	Column       int
	Concurrent   []string
	TouchedFiles []string
	GraphLine    string // Raw git graph line
}

func (c *Commit) ComputeFingerprint() {
	h := sha256.Sum256([]byte(c.Hash))
	c.Fingerprint = binary.BigEndian.Uint64(h[:8])
}

func (c *Commit) DetermineColor(parentColors []CommitColor) CommitColor {
	used := make(map[CommitColor]bool)
	for _, pc := range parentColors {
		used[pc] = true
	}

	preference := CommitColor(c.Fingerprint % 3)
	for i := 0; i < 3; i++ {
		candidate := CommitColor((int(preference) + i) % 3)
		if !used[candidate] {
			return candidate
		}
	}
	return preference
}

func (c *Commit) ColorConflict(commits map[string]*Commit) bool {
	for _, parentHash := range c.Parents {
		if parent, ok := commits[parentHash]; ok {
			if parent.Color == c.Color {
				return true
			}
		}
	}
	return false
}

// ════════════════════════════════════════════════════════════════════════════
// DAG STRUCTURE
// ════════════════════════════════════════════════════════════════════════════

type DAG struct {
	Commits      []*Commit
	CommitByHash map[string]*Commit
	Levels       [][]string
	MaxColumn    int
	RawGraph     string // Raw git log --graph output
}

func NewDAG() *DAG {
	return &DAG{
		Commits:      make([]*Commit, 0),
		CommitByHash: make(map[string]*Commit),
		Levels:       make([][]string, 0),
	}
}

func (d *DAG) AddCommit(c *Commit) {
	c.ComputeFingerprint()
	d.Commits = append(d.Commits, c)
	d.CommitByHash[c.Hash] = c
}

func (d *DAG) ComputeLayout() {
	assigned := make(map[string]int)
	column := 0

	for _, c := range d.Commits {
		parentCol := -1
		for _, ph := range c.Parents {
			if col, ok := assigned[ph]; ok {
				parentCol = col
				break
			}
		}

		if parentCol >= 0 {
			assigned[c.Hash] = parentCol
			c.Column = parentCol
		} else {
			assigned[c.Hash] = column
			c.Column = column
			column++
		}

		if c.Column > d.MaxColumn {
			d.MaxColumn = c.Column
		}
	}
}

func (d *DAG) AssignColors() {
	for _, c := range d.Commits {
		parentColors := make([]CommitColor, 0)
		for _, ph := range c.Parents {
			if parent, ok := d.CommitByHash[ph]; ok {
				parentColors = append(parentColors, parent.Color)
			}
		}
		c.Color = c.DetermineColor(parentColors)
	}
}

// ParseGitGraphLog parses git log --graph --oneline output into DAG with graph characters
func ParseGitGraphLog(output string) *DAG {
	dag := NewDAG()
	dag.RawGraph = output

	hashRegex := regexp.MustCompile(`([a-f0-9]{7,40})`)
	
	scanner := bufio.NewScanner(strings.NewReader(output))
	for scanner.Scan() {
		line := scanner.Text()
		cleanLine := stripAnsi(line)
		
		matches := hashRegex.FindStringSubmatch(cleanLine)
		if len(matches) < 2 {
			continue
		}
		hash := matches[1]
		
		graphEnd := strings.Index(cleanLine, hash)
		if graphEnd < 0 {
			continue
		}
		
		graphPart := cleanLine[:graphEnd]
		msgPart := cleanLine[graphEnd+len(hash):]
		msgPart = strings.TrimSpace(msgPart)
		
		commit := &Commit{
			Hash:      hash,
			ShortHash: hash[:7],
			Message:   msgPart,
			GraphLine: graphPart,
		}
		dag.AddCommit(commit)
	}
	
	return dag
}

func stripAnsi(s string) string {
	ansiRegex := regexp.MustCompile(`\x1b\[[0-9;]*m`)
	return ansiRegex.ReplaceAllString(s, "")
}

// ════════════════════════════════════════════════════════════════════════════
// TUI STYLES
// ════════════════════════════════════════════════════════════════════════════

var (
	verifiedStyle    = lipgloss.NewStyle().Foreground(lipgloss.Color("#FF6B6B")).Bold(true)
	proposedStyle    = lipgloss.NewStyle().Foreground(lipgloss.Color("#FFD93D")).Bold(true)
	speculativeStyle = lipgloss.NewStyle().Foreground(lipgloss.Color("#6BCB77")).Bold(true)

	conflictStyle = lipgloss.NewStyle().
			Background(lipgloss.Color("#8B0000")).
			Foreground(lipgloss.Color("#FFFFFF")).
			Bold(true)

	selectedStyle = lipgloss.NewStyle().
			Background(lipgloss.Color("#3D3D3D")).
			Foreground(lipgloss.Color("#FFFFFF"))

	headerStyle = lipgloss.NewStyle().
			Foreground(lipgloss.Color("#FF69B4")).
			Bold(true).
			BorderStyle(lipgloss.DoubleBorder()).
			BorderForeground(lipgloss.Color("#FF69B4")).
			Padding(0, 1)

	helpStyle = lipgloss.NewStyle().
			Foreground(lipgloss.Color("#888888"))

	dagLineStyle = lipgloss.NewStyle().
			Foreground(lipgloss.Color("#555555"))

	fingerprintStyle = lipgloss.NewStyle().
				Foreground(lipgloss.Color("#888888")).
				Italic(true)

	titleStyle = lipgloss.NewStyle().
			Foreground(lipgloss.Color("#FF69B4")).
			Bold(true)

	diffAddStyle = lipgloss.NewStyle().
			Foreground(lipgloss.Color("#98C379"))
	
	diffDelStyle = lipgloss.NewStyle().
			Foreground(lipgloss.Color("#E06C75"))
	
	diffHunkStyle = lipgloss.NewStyle().
			Foreground(lipgloss.Color("#61AFEF"))

	branchStyle = lipgloss.NewStyle().
			Foreground(lipgloss.Color("#C678DD")).
			Bold(true)
)

func styleForColor(c CommitColor) lipgloss.Style {
	switch c {
	case Verified:
		return verifiedStyle
	case Proposed:
		return proposedStyle
	case Speculative:
		return speculativeStyle
	}
	return lipgloss.NewStyle()
}

// ════════════════════════════════════════════════════════════════════════════
// KEYBINDINGS
// ════════════════════════════════════════════════════════════════════════════

type keyMap struct {
	Up          key.Binding
	Down        key.Binding
	Recolor     key.Binding
	Merge       key.Binding
	Fingerprint key.Binding
	Diff        key.Binding
	Occupancy   key.Binding
	Refresh     key.Binding
	Help        key.Binding
	Quit        key.Binding
}

func (k keyMap) ShortHelp() []key.Binding {
	return []key.Binding{k.Recolor, k.Merge, k.Fingerprint, k.Occupancy, k.Refresh, k.Help, k.Quit}
}

func (k keyMap) FullHelp() [][]key.Binding {
	return [][]key.Binding{
		{k.Up, k.Down},
		{k.Recolor, k.Merge},
		{k.Fingerprint, k.Diff},
		{k.Occupancy, k.Refresh, k.Help, k.Quit},
	}
}

var keys = keyMap{
	Up: key.NewBinding(
		key.WithKeys("up", "k"),
		key.WithHelp("↑/k", "up"),
	),
	Down: key.NewBinding(
		key.WithKeys("down", "j"),
		key.WithHelp("↓/j", "down"),
	),
	Recolor: key.NewBinding(
		key.WithKeys("r"),
		key.WithHelp("r", "recolor"),
	),
	Merge: key.NewBinding(
		key.WithKeys("m"),
		key.WithHelp("m", "merge"),
	),
	Fingerprint: key.NewBinding(
		key.WithKeys("f"),
		key.WithHelp("f", "fingerprint"),
	),
	Diff: key.NewBinding(
		key.WithKeys("d"),
		key.WithHelp("d", "diff"),
	),
	Occupancy: key.NewBinding(
		key.WithKeys("o"),
		key.WithHelp("o", "occupancy"),
	),
	Refresh: key.NewBinding(
		key.WithKeys("R"),
		key.WithHelp("R", "refresh"),
	),
	Help: key.NewBinding(
		key.WithKeys("?"),
		key.WithHelp("?", "help"),
	),
	Quit: key.NewBinding(
		key.WithKeys("q", "ctrl+c"),
		key.WithHelp("q", "quit"),
	),
}

// ════════════════════════════════════════════════════════════════════════════
// TUI MODEL
// ════════════════════════════════════════════════════════════════════════════

type Mode int

const (
	ModeDAG Mode = iota
	ModeFingerprint
	ModeDiff
	ModeMerge
	ModeOccupancy
)

type commitsLoadedMsg struct {
	commits []*Commit
	err     error
}

type commitDetailsLoadedMsg struct {
	details map[string]*CommitDetail
}

type diffLoadedMsg struct {
	hash string
	diff string
	err  error
}

type Model struct {
	dag          *DAG
	repo         *GitRepo
	occupancy    *RepoOccupancy
	constraint   *ColorConstraint
	cursor       int
	mode         Mode
	viewport     viewport.Model
	help         help.Model
	showHelp     bool
	width        int
	height       int
	statusMsg    string
	diffContent  string
	mergePreview string
	gradient     GradientFlow
	gradientIdx  uint64
	loading      bool
	currentBranch string
	branches     []string
	commitDetails map[string]*CommitDetail
}

func NewModel() Model {
	repo, err := NewGitRepo("")
	
	m := Model{
		dag:           NewDAG(),
		occupancy:     NewRepoOccupancy(),
		constraint:    &ColorConstraint{},
		cursor:        0,
		mode:          ModeDAG,
		help:          help.New(),
		showHelp:      false,
		gradient:      ComputeGradient(GaySeed, 0),
		gradientIdx:   0,
		loading:       true,
		commitDetails: make(map[string]*CommitDetail),
	}
	
	if err != nil {
		m.statusMsg = "Not a git repository - showing demo DAG"
		m.dag = createDemoDAG()
		m.dag.ComputeLayout()
		m.dag.AssignColors()
		m.loading = false
		for _, c := range m.dag.Commits {
			m.occupancy.Register(c.Hash, c.Color, c.TouchedFiles)
		}
	} else {
		m.repo = repo
	}
	
	return m
}

func createDemoDAG() *DAG {
	dag := NewDAG()
	
	commits := []*Commit{
		{Hash: "a1b2c3d4e5f6", ShortHash: "a1b2c3d", Message: "Initial commit", Author: "alice", Parents: []string{},
			TouchedFiles: []string{"README.md", "main.go"}},
		{Hash: "b2c3d4e5f6a1", ShortHash: "b2c3d4e", Message: "Add SPI color system", Author: "bob", Parents: []string{"a1b2c3d4e5f6"},
			TouchedFiles: []string{"spi.go", "main.go"}},
		{Hash: "c3d4e5f6a1b2", ShortHash: "c3d4e5f", Message: "Implement DAG visualization", Author: "alice", Parents: []string{"b2c3d4e5f6a1"},
			TouchedFiles: []string{"dag.go", "main.go"}},
		{Hash: "d4e5f6a1b2c3", ShortHash: "d4e5f6a", Message: "Add fingerprint ancestry", Author: "carol", Parents: []string{"b2c3d4e5f6a1"},
			TouchedFiles: []string{"fingerprint.go", "dag.go"}},
		{Hash: "e5f6a1b2c3d4", ShortHash: "e5f6a1b", Message: "Merge DAG and fingerprint", Author: "bob", Parents: []string{"c3d4e5f6a1b2", "d4e5f6a1b2c3"},
			TouchedFiles: []string{"merge.go", "main.go"}},
		{Hash: "f6a1b2c3d4e5", ShortHash: "f6a1b2c", Message: "Add color conflict detection", Author: "alice", Parents: []string{"e5f6a1b2c3d4"},
			TouchedFiles: []string{"conflict.go", "spi.go"}},
		{Hash: "a7b8c9d0e1f2", ShortHash: "a7b8c9d", Message: "Experimental: quantum coloring", Author: "dave", Parents: []string{"e5f6a1b2c3d4"},
			TouchedFiles: []string{"quantum.go", "dag.go"}},
		{Hash: "b8c9d0e1f2a7", ShortHash: "b8c9d0e", Message: "Fix: color constraint violation", Author: "carol", Parents: []string{"f6a1b2c3d4e5"},
			TouchedFiles: []string{"constraint.go", "conflict.go"}},
	}

	for _, c := range commits {
		dag.AddCommit(c)
	}

	return dag
}

func (m Model) loadCommits() tea.Msg {
	if m.repo == nil {
		return nil
	}
	
	commits, err := m.repo.GetCommits(100)
	return commitsLoadedMsg{commits: commits, err: err}
}

func (m Model) loadDiff(hash string) tea.Cmd {
	return func() tea.Msg {
		if m.repo == nil {
			return nil
		}
		diff, err := m.repo.GetDiff(hash)
		return diffLoadedMsg{hash: hash, diff: diff, err: err}
	}
}

func (m Model) loadCommitDetails() tea.Cmd {
	return func() tea.Msg {
		if m.repo == nil || len(m.dag.Commits) == 0 {
			return nil
		}
		
		hashes := make([]string, 0, len(m.dag.Commits))
		for _, c := range m.dag.Commits {
			hashes = append(hashes, c.Hash)
		}
		
		details := make(map[string]*CommitDetail)
		resultChan := m.repo.LoadCommitDetailsParallel(hashes, 4)
		for result := range resultChan {
			if result.Err == nil && result.Detail != nil {
				details[result.Hash] = result.Detail
			}
		}
		
		return commitDetailsLoadedMsg{details: details}
	}
}

func (m Model) Init() tea.Cmd {
	if m.repo != nil {
		return tea.Batch(
			func() tea.Msg { return m.loadCommits() },
			watchGitDir(m.repo.Path),
		)
	}
	return nil
}

func (m Model) Update(msg tea.Msg) (tea.Model, tea.Cmd) {
	switch msg := msg.(type) {
	case commitsLoadedMsg:
		if msg.err != nil {
			m.statusMsg = fmt.Sprintf("Error loading commits: %v", msg.err)
			m.loading = false
			return m, nil
		}
		
		m.dag = NewDAG()
		for _, c := range msg.commits {
			m.dag.AddCommit(c)
		}
		m.dag.ComputeLayout()
		m.dag.AssignColors()
		m.loading = false
		
		if m.repo != nil {
			m.currentBranch, _ = m.repo.GetCurrentBranch()
			m.branches, _ = m.repo.GetBranches()
		}
		
		m.occupancy = NewRepoOccupancy()
		
		return m, m.loadCommitDetails()
		
	case commitDetailsLoadedMsg:
		m.commitDetails = msg.details
		for _, c := range m.dag.Commits {
			if detail, ok := m.commitDetails[c.Hash]; ok {
				c.TouchedFiles = detail.Files
				m.occupancy.Register(c.Hash, c.Color, c.TouchedFiles)
			}
		}
		m.statusMsg = fmt.Sprintf("Loaded %d commits on %s", len(m.dag.Commits), m.currentBranch)
		return m, nil
		
	case diffLoadedMsg:
		if msg.err != nil {
			m.diffContent = fmt.Sprintf("Error loading diff: %v", msg.err)
		} else {
			m.diffContent = msg.diff
		}
		return m, nil
		
	case gitChangeMsg:
		m.statusMsg = "Repository changed, refreshing..."
		m.loading = true
		return m, tea.Batch(
			func() tea.Msg { return m.loadCommits() },
			watchGitDir(m.repo.Path),
		)

	case tea.KeyMsg:
		switch {
		case key.Matches(msg, keys.Quit):
			return m, tea.Quit

		case key.Matches(msg, keys.Up):
			if m.cursor > 0 {
				m.cursor--
			}

		case key.Matches(msg, keys.Down):
			if m.cursor < len(m.dag.Commits)-1 {
				m.cursor++
			}

		case key.Matches(msg, keys.Recolor):
			m.recolorSelected()

		case key.Matches(msg, keys.Merge):
			m.showMergePreview()

		case key.Matches(msg, keys.Fingerprint):
			m.mode = ModeFingerprint
			m.statusMsg = "Fingerprint ancestry view"

		case key.Matches(msg, keys.Diff):
			m.mode = ModeDiff
			if m.cursor >= 0 && m.cursor < len(m.dag.Commits) {
				commit := m.dag.Commits[m.cursor]
				if m.repo != nil {
					m.diffContent = "Loading diff..."
					return m, m.loadDiff(commit.Hash)
				} else {
					m.generateDiff()
				}
			}

		case key.Matches(msg, keys.Occupancy):
			m.mode = ModeOccupancy
			saturated := m.occupancy.SaturatedFiles()
			if len(saturated) > 0 {
				m.statusMsg = fmt.Sprintf("🎯 %d files SATURATED (pigeonhole conflict!)", len(saturated))
			} else if !m.occupancy.GuaranteeNoConflict() {
				m.statusMsg = "⚠️ Potential conflicts detected"
			} else {
				m.statusMsg = "✅ All files safe (no pigeonhole violations)"
			}

		case key.Matches(msg, keys.Refresh):
			if m.repo != nil {
				m.loading = true
				m.statusMsg = "Refreshing..."
				return m, func() tea.Msg { return m.loadCommits() }
			}

		case key.Matches(msg, keys.Help):
			m.showHelp = !m.showHelp

		case msg.String() == "esc":
			m.mode = ModeDAG
			m.statusMsg = ""

		case msg.String() == "g":
			m.gradientIdx++
			m.gradient = ComputeGradient(GaySeed, m.gradientIdx)
			m.statusMsg = fmt.Sprintf("Gradient idx=%d → %s", m.gradientIdx, m.gradient.GF3Name())

		case msg.String() == "G":
			if m.gradientIdx > 0 {
				m.gradientIdx--
			}
			m.gradient = ComputeGradient(GaySeed, m.gradientIdx)
			m.statusMsg = fmt.Sprintf("Gradient idx=%d → %s", m.gradientIdx, m.gradient.GF3Name())

		case msg.String() == "+", msg.String() == "=":
			m.gradientIdx += 100
			m.gradient = ComputeGradient(GaySeed, m.gradientIdx)
			m.statusMsg = fmt.Sprintf("Gradient idx=%d → %s σ=%s", m.gradientIdx, m.gradient.GF3Name(), m.gradient.SigmaSymbol())

		case msg.String() == "-", msg.String() == "_":
			if m.gradientIdx >= 100 {
				m.gradientIdx -= 100
			} else {
				m.gradientIdx = 0
			}
			m.gradient = ComputeGradient(GaySeed, m.gradientIdx)
			m.statusMsg = fmt.Sprintf("Gradient idx=%d → %s σ=%s", m.gradientIdx, m.gradient.GF3Name(), m.gradient.SigmaSymbol())
		}

	case tea.WindowSizeMsg:
		m.width = msg.Width
		m.height = msg.Height
		m.viewport.Width = msg.Width
		m.viewport.Height = msg.Height - 10
	}

	return m, nil
}

func (m *Model) recolorSelected() {
	if m.cursor >= 0 && m.cursor < len(m.dag.Commits) {
		commit := m.dag.Commits[m.cursor]

		parentColors := make(map[CommitColor]bool)
		for _, ph := range commit.Parents {
			if parent, ok := m.dag.CommitByHash[ph]; ok {
				parentColors[parent.Color] = true
			}
		}

		for i := 1; i <= 3; i++ {
			nextColor := CommitColor((int(commit.Color) + i) % 3)
			if !parentColors[nextColor] {
				commit.Color = nextColor
				m.statusMsg = fmt.Sprintf("Recolored %s to %s %s",
					commit.ShortHash, nextColor.Emoji(), nextColor.Name())
				return
			}
		}
		m.statusMsg = "No valid color available (all parent colors used)"
	}
}

func (m *Model) showMergePreview() {
	if m.cursor >= 0 && m.cursor < len(m.dag.Commits) {
		commit := m.dag.Commits[m.cursor]
		if len(commit.Parents) >= 2 {
			m.mode = ModeMerge

			var xorFP uint64
			for _, ph := range commit.Parents {
				if parent, ok := m.dag.CommitByHash[ph]; ok {
					xorFP ^= parent.Fingerprint
				}
			}

			m.mergePreview = fmt.Sprintf("Merge commit: %s\nParents: %v\nXOR Fingerprint: %016x\nMerge Color: %s",
				commit.ShortHash, commit.Parents, xorFP, commit.Color.Name())
		} else {
			m.statusMsg = "Not a merge commit"
		}
	}
}

func (m *Model) generateDiff() {
	if m.cursor >= 0 && m.cursor < len(m.dag.Commits) {
		commit := m.dag.Commits[m.cursor]

		var sb strings.Builder
		sb.WriteString(fmt.Sprintf("diff --gay a/%s b/%s\n", commit.ShortHash, commit.ShortHash))
		sb.WriteString(fmt.Sprintf("--- a/%s (parent)\n", commit.Parents))
		sb.WriteString(fmt.Sprintf("+++ b/%s (%s)\n", commit.ShortHash, commit.Color.Name()))
		sb.WriteString("@@ -1,3 +1,5 @@\n")
		sb.WriteString(" // Unchanged context\n")
		sb.WriteString(fmt.Sprintf("-%s// Removed in %s\n", commit.Color.Symbol(), commit.Color.Name()))
		sb.WriteString(fmt.Sprintf("+%s// Added in %s\n", commit.Color.Symbol(), commit.Color.Name()))
		sb.WriteString(fmt.Sprintf("+%s// Fingerprint: %016x\n", commit.Color.Symbol(), commit.Fingerprint))
		sb.WriteString(" // Unchanged context\n")

		if commit.ColorConflict(m.dag.CommitByHash) {
			sb.WriteString("\n⚠️  COLOR CONFLICT DETECTED\n")
			sb.WriteString("   Parent and child share same color!\n")
		}

		m.diffContent = sb.String()
	}
}

func (m Model) View() string {
	var sb strings.Builder

	header := headerStyle.Render("🏳️‍🌈 Gay-Git TUI")
	sb.WriteString(header)
	sb.WriteString("  ")

	if m.currentBranch != "" {
		sb.WriteString(branchStyle.Render(fmt.Sprintf("⎇ %s", m.currentBranch)))
		sb.WriteString("  ")
	}

	g := m.gradient
	gradientStr := fmt.Sprintf("⚗️ idx=%d 🔵%.1f 🔴%.1f σ=%s → %s",
		g.Index, g.GradIdx, g.GradSeed, g.SigmaSymbol(), g.GF3Name())
	sb.WriteString(fingerprintStyle.Render(gradientStr))
	sb.WriteString("\n\n")

	if m.loading {
		sb.WriteString("Loading commits...")
		return sb.String()
	}

	switch m.mode {
	case ModeDAG:
		sb.WriteString(m.renderDAG())
	case ModeFingerprint:
		sb.WriteString(m.renderFingerprints())
	case ModeDiff:
		sb.WriteString(m.renderDiff())
	case ModeMerge:
		sb.WriteString(m.renderMerge())
	case ModeOccupancy:
		sb.WriteString(m.renderOccupancy())
	}

	if m.statusMsg != "" {
		sb.WriteString("\n")
		sb.WriteString(helpStyle.Render(m.statusMsg))
	}

	sb.WriteString("\n\n")
	if m.showHelp {
		sb.WriteString(m.help.FullHelpView(keys.FullHelp()))
	} else {
		sb.WriteString(helpStyle.Render("Press ? for help | g/G: gradient ±1 | +/-: ±100 | R: refresh"))
	}

	return sb.String()
}

func (m Model) renderDAG() string {
	var sb strings.Builder

	sb.WriteString(titleStyle.Render("DAG View"))
	sb.WriteString("  ")
	sb.WriteString(verifiedStyle.Render("🔴 Verified(-)"))
	sb.WriteString("  ")
	sb.WriteString(proposedStyle.Render("🟡 Proposed(_)"))
	sb.WriteString("  ")
	sb.WriteString(speculativeStyle.Render("🔵 Speculative(+)"))
	sb.WriteString("\n\n")

	maxVisible := 20
	if m.height > 0 {
		maxVisible = m.height - 12
	}

	start := 0
	if m.cursor >= maxVisible {
		start = m.cursor - maxVisible + 1
	}
	end := start + maxVisible
	if end > len(m.dag.Commits) {
		end = len(m.dag.Commits)
	}

	for i := start; i < end; i++ {
		commit := m.dag.Commits[i]

		cursor := "  "
		if i == m.cursor {
			cursor = "▶ "
		}

		graphCol := strings.Repeat("│ ", commit.Column)
		graphCol += commit.Color.Symbol()
		graphCol += strings.Repeat(" │", m.dag.MaxColumn-commit.Column)

		conflict := ""
		if commit.ColorConflict(m.dag.CommitByHash) {
			conflict = conflictStyle.Render(" ⚠️ CONFLICT")
		}

		style := styleForColor(commit.Color)
		if i == m.cursor {
			style = style.Underline(true)
		}

		hashStr := style.Render(commit.ShortHash)
		
		author := ""
		if detail, ok := m.commitDetails[commit.Hash]; ok {
			author = helpStyle.Render(fmt.Sprintf(" <%s>", detail.Author))
		} else if commit.Author != "" {
			author = helpStyle.Render(fmt.Sprintf(" <%s>", commit.Author))
		}
		
		msg := commit.Message
		if len(msg) > 50 {
			msg = msg[:47] + "..."
		}

		line := fmt.Sprintf("%s%s %s %s %s%s%s",
			cursor,
			dagLineStyle.Render(graphCol),
			commit.Color.Emoji(),
			hashStr,
			msg,
			author,
			conflict,
		)

		sb.WriteString(line)
		sb.WriteString("\n")

		if len(commit.Parents) > 1 {
			mergeLines := strings.Repeat("│ ", commit.Column)
			mergeLines += "├─┤"
			sb.WriteString("  " + dagLineStyle.Render(mergeLines))
			sb.WriteString(fingerprintStyle.Render(fmt.Sprintf(" XOR: %016x", commit.Fingerprint)))
			sb.WriteString("\n")
		}
	}

	if len(m.dag.Commits) > maxVisible {
		sb.WriteString(helpStyle.Render(fmt.Sprintf("\n[%d/%d commits]", m.cursor+1, len(m.dag.Commits))))
	}

	return sb.String()
}

func (m Model) renderFingerprints() string {
	var sb strings.Builder

	sb.WriteString(titleStyle.Render("Fingerprint Ancestry"))
	sb.WriteString("\n\n")

	if m.cursor >= 0 && m.cursor < len(m.dag.Commits) {
		commit := m.dag.Commits[m.cursor]

		sb.WriteString(fmt.Sprintf("Commit: %s %s\n", commit.Color.Emoji(), commit.ShortHash))
		sb.WriteString(fmt.Sprintf("Fingerprint: %016x\n", commit.Fingerprint))
		sb.WriteString(fmt.Sprintf("Color (from FP mod 3): %d → %s\n", commit.Fingerprint%3, commit.Color.Name()))
		
		if detail, ok := m.commitDetails[commit.Hash]; ok {
			sb.WriteString(fmt.Sprintf("Author: %s <%s>\n", detail.Author, detail.AuthorEmail))
			sb.WriteString(fmt.Sprintf("Date: %s\n", detail.Date.Format(time.RFC822)))
			if len(detail.Files) > 0 {
				sb.WriteString(fmt.Sprintf("Files: %d\n", len(detail.Files)))
				for _, f := range detail.Files {
					if len(f) > 0 {
						sb.WriteString(fmt.Sprintf("  - %s\n", f))
					}
				}
			}
		}
		
		sb.WriteString("\nAncestry:\n")
		m.renderAncestry(&sb, commit, 0, make(map[string]bool))
	}

	sb.WriteString("\n")
	sb.WriteString(helpStyle.Render("Press ESC to return"))

	return sb.String()
}

func (m Model) renderAncestry(sb *strings.Builder, commit *Commit, depth int, visited map[string]bool) {
	if visited[commit.Hash] || depth > 5 {
		return
	}
	visited[commit.Hash] = true

	indent := strings.Repeat("  ", depth)
	style := styleForColor(commit.Color)

	sb.WriteString(fmt.Sprintf("%s%s %s %s\n",
		indent,
		commit.Color.Emoji(),
		style.Render(commit.ShortHash),
		fingerprintStyle.Render(fmt.Sprintf("[%016x]", commit.Fingerprint)),
	))

	for _, ph := range commit.Parents {
		if parent, ok := m.dag.CommitByHash[ph]; ok {
			m.renderAncestry(sb, parent, depth+1, visited)
		}
	}
}

func (m Model) renderDiff() string {
	var sb strings.Builder

	sb.WriteString(titleStyle.Render("Color-Aware Diff"))
	sb.WriteString("\n\n")
	
	lines := strings.Split(m.diffContent, "\n")
	for _, line := range lines {
		cleanLine := stripAnsi(line)
		if strings.HasPrefix(cleanLine, "+") && !strings.HasPrefix(cleanLine, "+++") {
			sb.WriteString(diffAddStyle.Render(line))
		} else if strings.HasPrefix(cleanLine, "-") && !strings.HasPrefix(cleanLine, "---") {
			sb.WriteString(diffDelStyle.Render(line))
		} else if strings.HasPrefix(cleanLine, "@@") {
			sb.WriteString(diffHunkStyle.Render(line))
		} else {
			sb.WriteString(line)
		}
		sb.WriteString("\n")
	}
	
	sb.WriteString("\n")
	sb.WriteString(helpStyle.Render("Press ESC to return"))

	return sb.String()
}

func (m Model) renderMerge() string {
	var sb strings.Builder

	sb.WriteString(titleStyle.Render("Merge Preview"))
	sb.WriteString("\n\n")
	sb.WriteString(m.mergePreview)
	sb.WriteString("\n\n")

	sb.WriteString("Color Compatibility:\n")
	sb.WriteString("  🔴─🟡 ✓  🔴─🔵 ✓  🟡─🔵 ✓\n")
	sb.WriteString("  🔴─🔴 ✗  🟡─🟡 ✗  🔵─🔵 ✗\n")

	sb.WriteString("\n")
	sb.WriteString(helpStyle.Render("Press ESC to return"))

	return sb.String()
}

func (m Model) renderOccupancy() string {
	var sb strings.Builder

	sb.WriteString(titleStyle.Render("File Occupancy (Pigeonhole Detection)"))
	sb.WriteString("\n\n")

	sb.WriteString("  ●  Safe (1 color)    ")
	sb.WriteString("◐  Caution (2 colors)  ")
	sb.WriteString("◉  CONFLICT (3 colors)\n\n")

	sb.WriteString("  Color bars: ")
	sb.WriteString(verifiedStyle.Render("█"))
	sb.WriteString(proposedStyle.Render("█"))
	sb.WriteString(speculativeStyle.Render("█"))
	sb.WriteString(" (commits per color)\n\n")

	type fileStat struct {
		path string
		fo   *FileOccupancy
	}
	var files []fileStat
	for path, fo := range m.occupancy.Files {
		files = append(files, fileStat{path, fo})
	}
	for i := 0; i < len(files); i++ {
		for j := i + 1; j < len(files); j++ {
			if files[j].fo.WarningLevel() > files[i].fo.WarningLevel() {
				files[i], files[j] = files[j], files[i]
			}
		}
	}

	maxFiles := 15
	if len(files) > maxFiles {
		files = files[:maxFiles]
	}

	for _, fs := range files {
		fo := fs.fo

		var indicator string
		switch fo.WarningLevel() {
		case Safe:
			indicator = lipgloss.NewStyle().Foreground(lipgloss.Color("#00FF00")).Render("●")
		case Caution:
			indicator = lipgloss.NewStyle().Foreground(lipgloss.Color("#FFFF00")).Render("◐")
		case Conflict:
			indicator = conflictStyle.Render("◉")
		}

		bar := ""
		if fo.Colors[Verified] > 0 {
			bar += verifiedStyle.Render(strings.Repeat("█", min(fo.Colors[Verified], 3)))
		}
		if fo.Colors[Proposed] > 0 {
			bar += proposedStyle.Render(strings.Repeat("█", min(fo.Colors[Proposed], 3)))
		}
		if fo.Colors[Speculative] > 0 {
			bar += speculativeStyle.Render(strings.Repeat("█", min(fo.Colors[Speculative], 3)))
		}

		barLen := fo.Colors[Verified] + fo.Colors[Proposed] + fo.Colors[Speculative]
		if barLen > 9 {
			barLen = 9
		}
		padding := strings.Repeat(" ", 9-barLen)

		sb.WriteString(fmt.Sprintf("  %s %s%s %s", indicator, bar, padding, fs.path))

		if fo.IsSaturated() {
			sb.WriteString(conflictStyle.Render(" ← PIGEONHOLE!"))
		}
		sb.WriteString("\n")
	}

	if len(m.occupancy.Files) > maxFiles {
		sb.WriteString(helpStyle.Render(fmt.Sprintf("\n  ... and %d more files", len(m.occupancy.Files)-maxFiles)))
	}

	sb.WriteString("\n")
	saturated := m.occupancy.SaturatedFiles()
	if len(saturated) > 0 {
		sb.WriteString(conflictStyle.Render(fmt.Sprintf("⚠ %d files have GUARANTEED conflicts\n", len(saturated))))
		sb.WriteString(helpStyle.Render("  (All 3 colors touch these files - merge will conflict)\n"))
	} else {
		sb.WriteString(lipgloss.NewStyle().Foreground(lipgloss.Color("#00FF00")).Bold(true).Render("✅ No pigeonhole violations\n"))
	}

	violations := m.constraint.ValidateDAG(m.dag)
	if len(violations) > 0 {
		sb.WriteString("\n")
		sb.WriteString(conflictStyle.Render(fmt.Sprintf("⚠ %d 3-color constraint violations:\n", len(violations))))
		for _, v := range violations {
			sb.WriteString(fmt.Sprintf("  %s\n", v))
		}
	}

	sb.WriteString("\n")
	sb.WriteString(helpStyle.Render("Press ESC to return"))

	return sb.String()
}

func min(a, b int) int {
	if a < b {
		return a
	}
	return b
}

// ════════════════════════════════════════════════════════════════════════════
// MAIN
// ════════════════════════════════════════════════════════════════════════════

func main() {
	p := tea.NewProgram(NewModel(), tea.WithAltScreen())
	if _, err := p.Run(); err != nil {
		fmt.Printf("Error: %v", err)
		os.Exit(1)
	}
}
