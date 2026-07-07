package astsoa

import (
	"runtime"
	"runtime/debug"
	"syscall"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
)

// BenchmarkSteadyState simulates the long-lived-process scenario (watch/LSP)
// where the SoA design must earn its keep: a whole project's ASTs stay live
// while work churns. Each iteration walks the entire project once (a proxy
// for a check pass — traversal is where SoA pays its +27% overhead) and
// allocates transient garbage (a proxy for checker allocations — what makes
// the GC re-scan the live AST, where SoA saves 26x).
//
// The garbage is pointer-free so its own scan cost is ~zero in both
// variants; what differs is (1) the scan cost of the live AST during each
// GC cycle and (2) the GC trigger cadence implied by each representation's
// live-heap size (GOGC semantics). Both effects are part of the honest
// comparison.
func BenchmarkSteadyState(b *testing.B) {
	const copies = 2
	const garbageChunk = 64 << 10
	const garbagePerIter = 64 << 20 // 64 MB of transient allocation per "check pass"

	churn := func() {
		var sink []byte
		for range garbagePerIter / garbageChunk {
			sink = make([]byte, garbageChunk)
		}
		runtime.KeepAlive(sink)
	}

	walkAoS := func(files []*ast.SourceFile) int {
		count := 0
		var walk func(n *ast.Node) bool
		visit := func(n *ast.Node) bool {
			count++
			return walk(n)
		}
		walk = func(n *ast.Node) bool {
			n.ForEachChild(visit)
			return false
		}
		for _, f := range files {
			walk(f.AsNode())
		}
		return count
	}

	walkSoA := func(arenas []*Arena) int {
		count := 0
		var a *Arena
		var walk func(i NodeIndex) bool
		visit := func(i NodeIndex) bool {
			count++
			return walk(i)
		}
		walk = func(i NodeIndex) bool {
			a.ForEachChild(i, visit)
			return false
		}
		for _, ar := range arenas {
			a = ar
			walk(1)
		}
		return count
	}

	numGC := func() uint32 {
		var ms runtime.MemStats
		runtime.ReadMemStats(&ms)
		return ms.NumGC
	}

	// cpuNs returns this process's cumulative user+system CPU time. Wall time
	// hides concurrent GC when idle cores absorb it; CPU time does not, and
	// CPU is what matters on saturated cores (CI, big parallel checks).
	cpuNs := func(b *testing.B) int64 {
		var ru syscall.Rusage
		if err := syscall.Getrusage(syscall.RUSAGE_SELF, &ru); err != nil {
			b.Fatal(err)
		}
		user := ru.Utime.Sec*1e9 + int64(ru.Utime.Usec)*1e3
		sys := ru.Stime.Sec*1e9 + int64(ru.Stime.Usec)*1e3
		return user + sys
	}

	run := func(b *testing.B, work func() int, gcOff bool) {
		if gcOff {
			prev := debug.SetGCPercent(-1)
			defer debug.SetGCPercent(prev)
		}
		runtime.GC()
		startGC := numGC()
		startCPU := cpuNs(b)
		b.ResetTimer()
		for range b.N {
			work()
			churn()
		}
		b.StopTimer()
		b.ReportMetric(float64(numGC()-startGC)/float64(b.N), "gc/op")
		b.ReportMetric(float64(cpuNs(b)-startCPU)/float64(b.N)/1e6, "cpums/op")
	}

	b.Run("aos-gcon", func(b *testing.B) {
		files := benchCorpus(b, copies)
		run(b, func() int { return walkAoS(files) }, false)
		runtime.KeepAlive(files)
	})

	b.Run("soa-gcon", func(b *testing.B) {
		var arenas []*Arena
		func() {
			files := benchCorpus(b, copies)
			for _, f := range files {
				arenas = append(arenas, FromSourceFile(f))
			}
		}()
		runtime.GC()
		run(b, func() int { return walkSoA(arenas) }, false)
		runtime.KeepAlive(arenas)
	})

	// GC-off variants isolate the pure work cost (P12 in its end-to-end
	// shape): with no GC, AoS should win by its traversal advantage.
	b.Run("aos-gcoff", func(b *testing.B) {
		files := benchCorpus(b, copies)
		run(b, func() int { return walkAoS(files) }, true)
		runtime.KeepAlive(files)
	})

	b.Run("soa-gcoff", func(b *testing.B) {
		var arenas []*Arena
		func() {
			files := benchCorpus(b, copies)
			for _, f := range files {
				arenas = append(arenas, FromSourceFile(f))
			}
		}()
		runtime.GC()
		run(b, func() int { return walkSoA(arenas) }, true)
		runtime.KeepAlive(arenas)
	})
}
