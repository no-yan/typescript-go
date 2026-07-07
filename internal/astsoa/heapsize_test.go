package astsoa

import (
	"runtime"
	"testing"
)

// TestHeapFootprint reports the retained heap of each representation for the
// same corpus. Not an assertion test — it prints the numbers the design doc
// tracks (hypothesis H-C: SoA retains less memory than AoS).
func TestHeapFootprint(t *testing.T) {
	if testing.Short() {
		t.Skip("short mode")
	}
	heap := func() float64 {
		runtime.GC()
		runtime.GC()
		var ms runtime.MemStats
		runtime.ReadMemStats(&ms)
		return float64(ms.HeapAlloc) / (1 << 20)
	}

	base := heap()

	files := benchCorpus(t, 2)
	withAoS := heap()

	var arenas []*Arena
	var totalNodes int
	for _, f := range files {
		a := FromSourceFile(f)
		totalNodes += a.NodeCount()
		arenas = append(arenas, a)
	}
	files = nil
	withSoA := heap()

	runtime.KeepAlive(arenas)
	t.Logf("nodes: %d", totalNodes)
	t.Logf("baseline:      %7.1f MB", base)
	t.Logf("AoS retained:  %7.1f MB (%.0f B/node)", withAoS-base, (withAoS-base)*(1<<20)/float64(totalNodes))
	t.Logf("SoA retained:  %7.1f MB (%.0f B/node)", withSoA-base, (withSoA-base)*(1<<20)/float64(totalNodes))
}
