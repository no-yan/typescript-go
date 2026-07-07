package astsoa

import (
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"testing"

	"github.com/microsoft/typescript-go/internal/ast"
	"github.com/microsoft/typescript-go/internal/core"
	"github.com/microsoft/typescript-go/internal/parser"
	"github.com/microsoft/typescript-go/internal/tspath"
)

// benchCorpus parses `copies` copies of the large compiler sources and
// returns the AoS source files. Callers decide what stays live.
func benchCorpus(tb testing.TB, copies int) []*ast.SourceFile {
	tb.Helper()
	submodule := filepath.Join("..", "..", "_submodules", "TypeScript", "src", "compiler")
	var files []*ast.SourceFile
	for c := range copies {
		for _, f := range []string{"parser.ts", "scanner.ts", "utilities.ts", "types.ts", "checker.ts", "binder.ts"} {
			text, err := os.ReadFile(filepath.Join(submodule, f))
			if err != nil {
				tb.Skipf("submodule source unavailable: %v", err)
			}
			name := fmt.Sprintf("/%d/%s", c, f)
			path := tspath.ToPath(name, "/", true)
			files = append(files, parser.ParseSourceFile(ast.SourceFileParseOptions{
				FileName: name,
				Path:     path,
			}, string(text), core.ScriptKindTS))
		}
	}
	return files
}

func liveHeapMB() float64 {
	var ms runtime.MemStats
	runtime.ReadMemStats(&ms)
	return float64(ms.HeapAlloc) / (1 << 20)
}

// BenchmarkGCCycle measures the cost of one forced GC cycle with different
// live-heap contents. The delta over `baseline` is the scan cost of the AST
// representation — the quantity the SoA design exists to reduce.
func BenchmarkGCCycle(b *testing.B) {
	const copies = 2

	b.Run("baseline", func(b *testing.B) {
		runtime.GC()
		b.ReportMetric(liveHeapMB(), "liveMB")
		b.ResetTimer()
		for range b.N {
			runtime.GC()
		}
	})

	b.Run("aos", func(b *testing.B) {
		files := benchCorpus(b, copies)
		runtime.GC()
		b.ReportMetric(liveHeapMB(), "liveMB")
		b.ResetTimer()
		for range b.N {
			runtime.GC()
		}
		runtime.KeepAlive(files)
	})

	b.Run("soa", func(b *testing.B) {
		var arenas []*Arena
		func() {
			files := benchCorpus(b, copies)
			for _, f := range files {
				arenas = append(arenas, FromSourceFile(f))
			}
		}()
		// The AoS files are unreachable now; collect them before measuring.
		runtime.GC()
		runtime.GC()
		b.ReportMetric(liveHeapMB(), "liveMB")
		b.ResetTimer()
		for range b.N {
			runtime.GC()
		}
		runtime.KeepAlive(arenas)
	})
}

// BenchmarkWalk measures full preorder traversal — the hottest AST access
// pattern — to quantify the indirection overhead of index-based children
// (design problem P12).
func BenchmarkWalk(b *testing.B) {
	files := benchCorpus(b, 1)
	arenas := make([]*Arena, len(files))
	for i, f := range files {
		arenas[i] = FromSourceFile(f)
	}

	var count int
	b.Run("aos", func(b *testing.B) {
		var walk func(n *ast.Node) bool
		visit := func(n *ast.Node) bool {
			count++
			return walk(n)
		}
		walk = func(n *ast.Node) bool {
			n.ForEachChild(visit)
			return false
		}
		b.ResetTimer()
		for range b.N {
			count = 0
			for _, f := range files {
				walk(f.AsNode())
			}
		}
		b.ReportMetric(float64(b.Elapsed().Nanoseconds())/float64(b.N)/float64(count), "ns/node")
	})

	b.Run("soa", func(b *testing.B) {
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
		b.ResetTimer()
		for range b.N {
			count = 0
			for _, ar := range arenas {
				a = ar
				walk(1)
			}
		}
		b.ReportMetric(float64(b.Elapsed().Nanoseconds())/float64(b.N)/float64(count), "ns/node")
	})
}
