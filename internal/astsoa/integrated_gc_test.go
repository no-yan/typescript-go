package astsoa

import (
	"os"
	"runtime"
	"runtime/pprof"
	"slices"
	"sort"
	"testing"
	"time"

	"github.com/microsoft/typescript-go/internal/ast"
)

// TestIntegratedGCCycle is the integrated measurement this project builds
// toward: the same real corpus (src/compiler + bundled es2020 libs), checked
// once with the stock AoS pipeline and once with the arena pipeline, GC scan
// cost measured per stage within a single run (absolute numbers drift with
// machine state; comparisons must close within one run).
//
// Coverage caveat, reported alongside the numbers: the arena checker types
// the ported expression slice only — sites outside it resolve to interned
// Unsupported markers and build no type structure. The typed/unsupported
// split below is what makes the comparison honest.
func TestIntegratedGCCycle(t *testing.T) {
	if testing.Short() {
		t.Skip("short mode")
	}

	gcCycle := func(label string) {
		runtime.GC()
		var ms runtime.MemStats
		runtime.ReadMemStats(&ms)
		const n = 15
		durs := make([]time.Duration, n)
		for i := range n {
			start := time.Now()
			runtime.GC()
			durs[i] = time.Since(start)
		}
		slices.Sort(durs)
		t.Logf("%-14s live %6.1f MB  gc cycle min %6.2f ms  median %6.2f ms",
			label, float64(ms.HeapAlloc)/(1<<20),
			float64(durs[0].Microseconds())/1000, float64(durs[n/2].Microseconds())/1000)
	}

	pc := programCase{
		name:   "compiler-corpus",
		config: `"target": "es2020", "lib": ["es2020"], "module": "nodenext", "moduleResolution": "nodenext"`,
		files:  loadCompilerCorpus(t),
	}

	gcCycle("baseline")

	// ---- AoS pipeline ----
	{
		p, _, done := buildOracle(t, pc) // parses and binds
		gcCycle("bound(AoS)")
		diags := p.GetSemanticDiagnosticsWithoutNoEmitFiltering(t.Context(), p.GetSourceFiles())
		gcCycle("checked(AoS)")
		runtime.KeepAlive(diags)
		runtime.KeepAlive(p) // the checker pool (the type world) hangs off p
		done()
	}
	gcCycle("baseline2")

	// ---- AoS pipeline, single checker ----
	// The default pool checks with 4 checkers, each holding its own type
	// world (lib types duplicated per checker). This is production shape,
	// but the single-checker state is the conservative comparison base.
	{
		pc1 := pc
		pc1.config = pc.config + `, "singleThreaded": true`
		p, _, done := buildOracle(t, pc1)
		diags := p.GetSemanticDiagnosticsWithoutNoEmitFiltering(t.Context(), p.GetSourceFiles())
		gcCycle("checked(AoS,1)")
		runtime.KeepAlive(diags)
		runtime.KeepAlive(p)
		done()
	}
	gcCycle("baseline3")

	// ---- Arena pipeline ----
	p, _, done := buildOracle(t, pc)
	ps, idxMaps := buildArenaProgram(t, p)
	opts := p.Options()

	// Collect expression sites while the AoS AST is still alive. The site
	// list itself is pointer-free ([]NodeRef). Property-access name
	// positions are excluded the same way the corpus lockstep excludes them.
	var sites []NodeRef
	for fi, f := range p.GetSourceFiles() {
		aid := ArenaId(fi + 1)
		idx := idxMaps[aid]
		var walk func(n *ast.Node) bool
		walk = func(n *ast.Node) bool {
			if ast.IsExpressionNode(n) &&
				!(n.Kind == ast.KindIdentifier && ast.IsPropertyAccessExpression(n.Parent) && n.Parent.Name() == n) {
				sites = append(sites, NodeRef{Arena: aid, Node: idx[n]})
			}
			n.ForEachChild(walk)
			return false
		}
		f.AsNode().ForEachChild(walk)
	}

	// Drop every AoS reference: what remains live is the arena program.
	done()
	p = nil
	idxMaps = nil
	gcCycle("bound-arena")

	tr := NewTypeResolver(ps, opts)
	ec := NewExprChecker(tr)
	typed, unsupported := 0, 0
	reasons := map[string]int{}
	for _, nr := range sites {
		got := ec.CheckExpression(nr)
		if reason, bad := tr.Arena().IsUnsupported(got); bad {
			unsupported++
			reasons[reason]++
		} else {
			typed++
		}
	}
	gcCycle("checked-arena")

	// Empirical scan-source decomposition: drop suspect structures in
	// stages and re-measure. Each stage destroys usability — measurement
	// only, must stay last. Stage 1: checker caches with string keys or
	// pointer-bearing values. Stage 2: build-time string interner maps (a
	// finished design would drop or offset-encode these after binding).
	// Stage 3: the string tables themselves ([]string headers; a slab+offset
	// encoding would make them noscan).
	ec.resolvedSigs = nil
	ec.flowLoopCache = nil
	ec.switchWitnesses = nil
	ec.switchTypes = nil
	ec.varianceCache = nil
	gcCycle("-strcaches")
	for _, bf := range ps.Files[1:] {
		bf.Arena.strs = nil
	}
	ps.gstrs = nil
	gcCycle("-interners")
	for _, bf := range ps.Files[1:] {
		bf.Arena.strData, bf.Arena.strOff = nil, nil
	}
	ps.gdata, ps.goff = nil, nil
	gcCycle("-strtables")

	// SOA_HEAPPROF=<path> dumps the checked-arena live set for scan-source
	// analysis (what remains scannable: interners, table headers, ...).
	if path := os.Getenv("SOA_HEAPPROF"); path != "" {
		f, err := os.Create(path)
		if err != nil {
			t.Fatal(err)
		}
		runtime.GC()
		if err := pprof.WriteHeapProfile(f); err != nil {
			t.Fatal(err)
		}
		f.Close()
		t.Logf("heap profile written to %s", path)
	}

	type rc struct {
		reason string
		n      int
	}
	top := make([]rc, 0, len(reasons))
	for r, n := range reasons {
		top = append(top, rc{r, n})
	}
	sort.Slice(top, func(i, j int) bool { return top[i].n > top[j].n })
	if len(top) > 12 {
		top = top[:12]
	}
	t.Logf("coverage: %d expression sites: %d typed (%.1f%%), %d unsupported; top reasons: %v",
		typed+unsupported, typed, 100*float64(typed)/float64(typed+unsupported), unsupported, top)

	runtime.KeepAlive(ec)
	runtime.KeepAlive(sites)
}
