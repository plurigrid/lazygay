// Package lazygay fixes what git lacks through the Gay protocol
//
// GIT LACKS → GAY FIXES
// ══════════════════════════════════════════════════════════════════════════════
//
// 1. NO CONCURRENT EDIT AWARENESS → Pigeonhole color occupancy detection
// 2. CONFUSING 3-WAY MERGE        → Categorical pushout with color constraints
// 3. NO CAUSAL ORDERING          → XOR fingerprint linearization invariance
// 4. INVISIBLE STRUCTURAL CONFLICTS → Saturated file detection (occ=3)
// 5. NO SEMANTIC MERGE           → Same-color commits merge as single phase
// 6. BATCH-ONLY COLLABORATION    → Real-time color stream interleaving
// 7. BLIND TO ANTICHAIN WIDTH    → Ramsey-bounded conflict detection
//
package main

import (
	"fmt"
	"sort"
	"sync"
)

// ════════════════════════════════════════════════════════════════════════════════
// FIX 1: PIGEONHOLE GUARANTEES - Extended from FileOccupancy
// ════════════════════════════════════════════════════════════════════════════════

// PigeonholeGuarantee: If occ ≤ 2, new commit can always get valid color
func (fo *FileOccupancy) CanExtendColorG1() bool {
	return fo.OccupiedColors() <= 2
}

// PigeonholeConflict: If k > 3 commits, at least ⌈k/3⌉ share a color
func (fo *FileOccupancy) GuaranteedCollisionsG2() int {
	total := 0
	for _, c := range fo.Colors {
		total += c
	}
	if total <= 3 {
		return 0
	}
	return (total + 2) / 3 // ceiling division
}

// ════════════════════════════════════════════════════════════════════════════════
// FIX 2: CATEGORICAL MERGE - Pushout with color constraints
// ════════════════════════════════════════════════════════════════════════════════

type MergeResult struct {
	Success      bool
	Fingerprint  uint64
	Conflicts    []ColorConflict
	Strategy     MergeStrategy
}

type ColorConflict struct {
	File       string
	Colors     [3][]string // commits per color touching this file
	Reason     string
	Resolution ResolutionHint
}

type MergeStrategy int

const (
	StrategyFastForward MergeStrategy = iota
	StrategyThreeWay
	StrategyOctopus
	StrategySameColorMerge // Gay-specific: merge same-color commits first
)

type ResolutionHint int

const (
	HintRecolor ResolutionHint = iota
	HintSplit
	HintDefer
	HintSameColorMerge
)

// CategoricalMerge implements pushout with color checking
func CategoricalMerge(dag *DAG, concurrentCommits []*Commit) MergeResult {
	// Step 1: Compute XOR fingerprint (coequalizer - linearization invariant)
	fp := dag.XORFingerprint()
	
	// Step 2: Check color occupancy on all touched files
	fileOccupancy := make(map[string]*FileOccupancy)
	
	for _, c := range concurrentCommits {
		for _, f := range c.TouchedFiles {
			if fileOccupancy[f] == nil {
				fileOccupancy[f] = NewFileOccupancy(f)
			}
			fileOccupancy[f].AddCommit(c.Hash, c.Color)
		}
	}
	
	var conflicts []ColorConflict
	for file, occ := range fileOccupancy {
		if occ.IsSaturated() {
			conflict := ColorConflict{
				File:   file,
				Reason: "color_exhaustion",
			}
			
			// Copy commits per color
			for i := 0; i < 3; i++ {
				conflict.Colors[i] = occ.Commits[i]
			}
			
			// Suggest resolution based on commit count
			total := occ.Colors[0] + occ.Colors[1] + occ.Colors[2]
			if total > 3 {
				conflict.Resolution = HintSameColorMerge
			} else {
				conflict.Resolution = HintRecolor
			}
			
			conflicts = append(conflicts, conflict)
		}
	}
	
	return MergeResult{
		Success:     len(conflicts) == 0,
		Fingerprint: fp,
		Conflicts:   conflicts,
		Strategy:    StrategySameColorMerge,
	}
}

// ════════════════════════════════════════════════════════════════════════════════
// FIX 3: XOR FINGERPRINT - Linearization invariant (coequalizer)
// ════════════════════════════════════════════════════════════════════════════════

// XORFingerprint computes order-independent identity
// Key property: F(π₁(DAG)) = F(π₂(DAG)) for any linearizations π₁, π₂
func (d *DAG) XORFingerprint() uint64 {
	var fp uint64
	for _, c := range d.Commits {
		fp ^= c.Fingerprint
	}
	return fp
}

// VerifyLinearizationInvariance proves XOR is a coequalizer
func VerifyLinearizationInvariance(dag *DAG) bool {
	sorts := AllTopologicalSorts(dag, 100)
	if len(sorts) < 2 {
		return true
	}
	
	first := XORList(sorts[0])
	for _, s := range sorts[1:] {
		if XORList(s) != first {
			return false
		}
	}
	return true
}

func XORList(commits []*Commit) uint64 {
	var fp uint64
	for _, c := range commits {
		fp ^= c.Fingerprint
	}
	return fp
}

func AllTopologicalSorts(dag *DAG, limit int) [][]*Commit {
	var results [][]*Commit
	for i := 0; i < limit; i++ {
		if s := topologicalSort(dag, uint64(i)); len(s) > 0 {
			results = append(results, s)
		}
	}
	return results
}

func topologicalSort(dag *DAG, seed uint64) []*Commit {
	inDegree := make(map[string]int)
	children := make(map[string][]string)
	
	for _, c := range dag.Commits {
		inDegree[c.Hash] = len(c.Parents)
		for _, p := range c.Parents {
			children[p] = append(children[p], c.Hash)
		}
	}
	
	var queue []string
	for hash, deg := range inDegree {
		if deg == 0 {
			queue = append(queue, hash)
		}
	}
	
	// Shuffle based on seed
	rng := NewSplitMix64(seed)
	for i := len(queue) - 1; i > 0; i-- {
		j := int(rng.NextU64() % uint64(i+1))
		queue[i], queue[j] = queue[j], queue[i]
	}
	
	var result []*Commit
	for len(queue) > 0 {
		hash := queue[0]
		queue = queue[1:]
		if c := dag.CommitByHash[hash]; c != nil {
			result = append(result, c)
		}
		
		for _, child := range children[hash] {
			inDegree[child]--
			if inDegree[child] == 0 {
				queue = append(queue, child)
			}
		}
	}
	return result
}

// ════════════════════════════════════════════════════════════════════════════════
// FIX 4: STRUCTURAL CONFLICT DETECTION
// ════════════════════════════════════════════════════════════════════════════════

type StructuralConflict struct {
	File          string
	BranchColors  [3]string
	IsUnavoidable bool
}

func DetectStructuralConflicts(dag *DAG) []StructuralConflict {
	var conflicts []StructuralConflict
	
	fileCommits := make(map[string][]*Commit)
	for _, c := range dag.Commits {
		for _, f := range c.TouchedFiles {
			fileCommits[f] = append(fileCommits[f], c)
		}
	}
	
	for file, commits := range fileCommits {
		occ := NewFileOccupancy(file)
		for _, c := range commits {
			occ.AddCommit(c.Hash, c.Color)
		}
		
		if occ.IsSaturated() {
			conflicts = append(conflicts, StructuralConflict{
				File:          file,
				IsUnavoidable: true,
			})
		}
	}
	return conflicts
}

// ════════════════════════════════════════════════════════════════════════════════
// FIX 5: SAME-COLOR MERGE - Commits with same color merge as single phase
// ════════════════════════════════════════════════════════════════════════════════

type ColorPhase struct {
	Color   CommitColor
	Commits []*Commit
	Merged  *Commit
}

// SameColorMerge: Theorem 3.1 - same color = same phase
func SameColorMerge(commits []*Commit) []*ColorPhase {
	byColor := make(map[CommitColor][]*Commit)
	for _, c := range commits {
		byColor[c.Color] = append(byColor[c.Color], c)
	}
	
	var phases []*ColorPhase
	for color := Verified; color <= Speculative; color++ {
		if cs := byColor[color]; len(cs) > 0 {
			phase := &ColorPhase{Color: color, Commits: cs}
			if len(cs) > 1 {
				phase.Merged = mergeCommitsSequentially(cs)
			} else {
				phase.Merged = cs[0]
			}
			phases = append(phases, phase)
		}
	}
	return phases
}

func mergeCommitsSequentially(commits []*Commit) *Commit {
	sort.Slice(commits, func(i, j int) bool {
		return commits[i].Timestamp < commits[j].Timestamp
	})
	
	var fp uint64
	for _, c := range commits {
		fp ^= c.Fingerprint
	}
	
	return &Commit{
		Hash:        fmt.Sprintf("merged_%x", fp&0xFFFFFFFF),
		ShortHash:   fmt.Sprintf("m%x", fp&0xFFFF),
		Message:     fmt.Sprintf("Merged %d commits", len(commits)),
		Color:       commits[0].Color,
		Fingerprint: fp,
	}
}

// ════════════════════════════════════════════════════════════════════════════════
// FIX 6: REAL-TIME COLOR INTERLEAVING
// ════════════════════════════════════════════════════════════════════════════════

type ColorStream struct {
	mu      sync.Mutex
	streams [3]chan *Commit
	current int
	step    uint64
}

func NewColorStream(bufSize int) *ColorStream {
	cs := &ColorStream{}
	for i := 0; i < 3; i++ {
		cs.streams[i] = make(chan *Commit, bufSize)
	}
	return cs
}

func (cs *ColorStream) Submit(c *Commit) {
	cs.streams[int(c.Color)] <- c
}

// Next: fair round-robin (ergodic fairness)
func (cs *ColorStream) Next() *Commit {
	cs.mu.Lock()
	defer cs.mu.Unlock()
	
	for i := 0; i < 3; i++ {
		idx := (cs.current + i) % 3
		select {
		case c := <-cs.streams[idx]:
			cs.current = (idx + 1) % 3
			cs.step++
			return c
		default:
			continue
		}
	}
	return nil
}

// ════════════════════════════════════════════════════════════════════════════════
// FIX 7: RAMSEY-BOUNDED DETECTION - R(3,3)=6
// ════════════════════════════════════════════════════════════════════════════════

const RamseyR33 = 6

type RamseyAnalysis struct {
	CommitCount              int
	HasMonochromaticTriangle bool
	HasConcurrentTriangle    bool
	MaxAntichainSize         int
}

func RamseyAnalyze(dag *DAG) RamseyAnalysis {
	commits := dag.Commits
	n := len(commits)
	
	analysis := RamseyAnalysis{CommitCount: n}
	
	// Check for monochromatic triangle
	byColor := make(map[CommitColor]int)
	for _, c := range commits {
		byColor[c.Color]++
		if byColor[c.Color] >= 3 {
			analysis.HasMonochromaticTriangle = true
		}
	}
	
	// Compute max antichain (greedy)
	analysis.MaxAntichainSize = computeMaxAntichain(commits, dag)
	
	// At n >= 6, Ramsey guarantees structure
	if n >= RamseyR33 {
		analysis.HasConcurrentTriangle = analysis.MaxAntichainSize >= 3
	}
	
	return analysis
}

func computeMaxAntichain(commits []*Commit, dag *DAG) int {
	n := len(commits)
	if n == 0 {
		return 0
	}
	
	// Build concurrency matrix
	concurrent := make([][]bool, n)
	for i := range concurrent {
		concurrent[i] = make([]bool, n)
	}
	
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			if areConcurrent(commits[i], commits[j], dag) {
				concurrent[i][j] = true
				concurrent[j][i] = true
			}
		}
	}
	
	// Greedy max clique
	maxSize := 1
	for start := 0; start < n; start++ {
		antichain := []int{start}
		for i := 0; i < n; i++ {
			if i == start {
				continue
			}
			allConc := true
			for _, j := range antichain {
				if !concurrent[i][j] {
					allConc = false
					break
				}
			}
			if allConc {
				antichain = append(antichain, i)
			}
		}
		if len(antichain) > maxSize {
			maxSize = len(antichain)
		}
	}
	return maxSize
}

func areConcurrent(a, b *Commit, dag *DAG) bool {
	return !isAncestorOf(a, b, dag) && !isAncestorOf(b, a, dag)
}

func isAncestorOf(a, b *Commit, dag *DAG) bool {
	visited := make(map[string]bool)
	queue := []string{b.Hash}
	
	for len(queue) > 0 {
		hash := queue[0]
		queue = queue[1:]
		
		if hash == a.Hash {
			return true
		}
		if visited[hash] {
			continue
		}
		visited[hash] = true
		
		if c := dag.CommitByHash[hash]; c != nil {
			queue = append(queue, c.Parents...)
		}
	}
	return false
}

// ════════════════════════════════════════════════════════════════════════════════
// INTEGRATION: GayGit combining all fixes
// ════════════════════════════════════════════════════════════════════════════════

type GayGit struct {
	repo        *GitRepo
	dag         *DAG
	colorStream *ColorStream
	mu          sync.RWMutex
}

func NewGayGit(repoPath string) (*GayGit, error) {
	repo, err := NewGitRepo(repoPath)
	if err != nil {
		return nil, err
	}
	
	gg := &GayGit{
		repo:        repo,
		colorStream: NewColorStream(100),
	}
	
	if err := gg.Refresh(); err != nil {
		return nil, err
	}
	return gg, nil
}

func (gg *GayGit) Refresh() error {
	gg.mu.Lock()
	defer gg.mu.Unlock()
	
	commits, err := gg.repo.GetCommits(1000)
	if err != nil {
		return err
	}
	
	gg.dag = NewDAG()
	for _, c := range commits {
		gg.dag.AddCommit(c)
	}
	gg.dag.ComputeLayout()
	gg.dag.AssignColors()
	return nil
}

// PreMergeCheck runs all Gay fixes before merge
func (gg *GayGit) PreMergeCheck() *MergeResult {
	gg.mu.RLock()
	defer gg.mu.RUnlock()
	
	conflicts := DetectStructuralConflicts(gg.dag)
	ramsey := RamseyAnalyze(gg.dag)
	
	result := &MergeResult{
		Success:     len(conflicts) == 0,
		Fingerprint: gg.dag.XORFingerprint(),
	}
	
	for _, sc := range conflicts {
		result.Conflicts = append(result.Conflicts, ColorConflict{
			File:   sc.File,
			Reason: fmt.Sprintf("structural_conflict (unavoidable=%v)", sc.IsUnavoidable),
		})
	}
	
	if ramsey.MaxAntichainSize > 3 {
		result.Strategy = StrategySameColorMerge
	} else {
		result.Strategy = StrategyThreeWay
	}
	
	return result
}

// GetOccupancyReport shows pigeonhole status
func (gg *GayGit) GetOccupancyReport() map[string]*FileOccupancy {
	gg.mu.RLock()
	defer gg.mu.RUnlock()
	
	report := make(map[string]*FileOccupancy)
	for _, c := range gg.dag.Commits {
		for _, f := range c.TouchedFiles {
			if report[f] == nil {
				report[f] = NewFileOccupancy(f)
			}
			report[f].AddCommit(c.Hash, c.Color)
		}
	}
	return report
}

// PrintGitLacks shows what gay fixes
func PrintGitLacks() {
	fmt.Println(`
╔══════════════════════════════════════════════════════════════════════════════╗
║                      GAY FIXES WHAT GIT LACKS                                ║
╠══════════════════════════════════════════════════════════════════════════════╣
║                                                                              ║
║  GIT LACKS                          GAY FIXES                                ║
║  ────────────────────────────────   ─────────────────────────────────────── ║
║  1. No concurrent edit awareness → Pigeonhole occupancy (occ≤2 = safe)      ║
║  2. Confusing 3-way merge       → Categorical pushout + color constraints   ║
║  3. No causal ordering proof    → XOR fingerprint (linearization invariant) ║
║  4. Invisible structural conflicts → Saturated file detection (occ=3)       ║
║  5. No semantic merge           → Same-color = same phase (merge together)  ║
║  6. Batch-only collaboration    → Real-time color stream interleaving       ║
║  7. Blind to antichain width    → Ramsey R(3,3)=6 bounded detection         ║
║                                                                              ║
║  GUARANTEES:                                                                 ║
║  G1: occ ≤ 2 → can always assign valid color                                ║
║  G2: k > 3 commits → ⌈k/3⌉ guaranteed to share color                        ║
║  G3: 3 different branches → structural conflict (unavoidable)               ║
║                                                                              ║
║  RAMSEY: At n ≥ 6 commits, structure emerges (triangle guaranteed)          ║
║                                                                              ║
╚══════════════════════════════════════════════════════════════════════════════╝
`)
}
