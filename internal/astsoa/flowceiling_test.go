package astsoa

import (
	"runtime"
	"testing"

	"github.com/microsoft/typescript-go/internal/binder"
)

// BenchmarkGCCycleBound measures the GC-cycle ceiling for binder-created
// state (symbols + locals tables + flow graph): the delta between holding
// parsed files and holding bound files is the scan cost that arena-izing
// binder output could remove at most. Flow-graph-only attribution comes from
// the heap profile share (newFlowNode paths / binder total).
func BenchmarkGCCycleBound(b *testing.B) {
	const copies = 2

	measure := func(b *testing.B, bind bool) {
		files := benchCorpus(b, copies)
		if bind {
			for _, f := range files {
				binder.BindSourceFile(f)
			}
		}
		runtime.GC()
		b.ReportMetric(liveHeapMB(), "liveMB")
		b.ResetTimer()
		for range b.N {
			runtime.GC()
		}
		runtime.KeepAlive(files)
	}

	b.Run("parsed", func(b *testing.B) { measure(b, false) })
	b.Run("bound", func(b *testing.B) { measure(b, true) })
}
