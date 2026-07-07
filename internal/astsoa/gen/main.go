package main

import (
	"flag"
	"fmt"
	"go/format"
	"os"
	"path/filepath"
)

func main() {
	schemaPath := flag.String("schema", "_scripts/ast.json", "path to ast.json")
	outDir := flag.String("out", "internal/astsoa", "output directory")
	flag.Parse()

	s, err := LoadSchema(*schemaPath)
	if err != nil {
		fatal(err)
	}
	defs := prepare(s)

	write(filepath.Join(*outDir, "soa_generated.go"), emitSoa(defs))
	write(filepath.Join(*outDir, "convert_generated.go"), emitConvert(defs))
	write(filepath.Join(*outDir, "fieldcheck_generated_test.go"), emitFieldCheck(defs))
	fmt.Printf("generated %d payload types\n", len(defs))
}

func write(path, src string) {
	formatted, err := format.Source([]byte(src))
	if err != nil {
		// Write unformatted output so the error is debuggable.
		_ = os.WriteFile(path, []byte(src), 0o644)
		fatal(fmt.Errorf("%s: gofmt: %w", path, err))
	}
	if err := os.WriteFile(path, formatted, 0o644); err != nil {
		fatal(err)
	}
}

func fatal(err error) {
	fmt.Fprintln(os.Stderr, err)
	os.Exit(1)
}
