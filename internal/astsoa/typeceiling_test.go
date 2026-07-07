package astsoa

import (
	"runtime"
	"slices"
	"testing"
	"time"

	"github.com/microsoft/typescript-go/internal/bundled"
	"github.com/microsoft/typescript-go/internal/compiler"
	"github.com/microsoft/typescript-go/internal/core"
	"github.com/microsoft/typescript-go/internal/repo"
	"github.com/microsoft/typescript-go/internal/tsoptions"
	"github.com/microsoft/typescript-go/internal/tspath"
	"github.com/microsoft/typescript-go/internal/vfs/osvfs"
)

// TestTypeWorldGCCeiling measures, on a real compile of the TypeScript
// compiler sources, how much each pipeline stage's live state adds to one
// forced GC cycle. The checked−bound delta is the scan cost of the type
// world (types, node/symbol links, caches) — the ceiling for arena-izing
// checker state. Companion to the binder ceiling in flowceiling_test.go.
func TestTypeWorldGCCeiling(t *testing.T) {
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
		t.Logf("%-8s live %6.1f MB  gc cycle min %6.2f ms  median %6.2f ms",
			label, float64(ms.HeapAlloc)/(1<<20),
			float64(durs[0].Microseconds())/1000, float64(durs[n/2].Microseconds())/1000)
	}

	fs := bundled.WrapFS(osvfs.FS())
	configPath := tspath.CombinePaths(tspath.NormalizeSlashes(repo.TypeScriptSubmodulePath()), "src", "compiler", "tsconfig.json")
	host := compiler.NewCompilerHost(tspath.GetDirectoryPath(configPath), fs, bundled.LibPath(), nil, nil)
	parsed, errs := tsoptions.GetParsedCommandLineOfConfigFile(configPath, &core.CompilerOptions{}, nil, host, nil)
	if len(errs) != 0 {
		t.Fatalf("config errors: %v", errs)
	}

	gcCycle("baseline")

	p := compiler.NewProgram(compiler.ProgramOptions{Config: parsed, Host: host})
	gcCycle("parsed")

	p.BindSourceFiles()
	gcCycle("bound")

	diags := p.GetSemanticDiagnosticsWithoutNoEmitFiltering(t.Context(), p.GetSourceFiles())
	gcCycle("checked")

	runtime.KeepAlive(diags)
	runtime.KeepAlive(p)
}
