package translate

import (
	"bytes"
	"encoding/json"
	"fmt"
	"go/importer"
	"go/token"
	"go/types"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
)

// loadPackages runs go list on the package in opts.Dir: it sets the export
// data files and the modules of the dependencies, and the import path and
// the module of the package if they are not set.
//
// If go list fails, it returns its error. There is no fallback that
// type-checks the dependencies from source: on a large module it can take
// more than an hour (issue #112).
func loadPackages(opts *Options) error {
	if err := CheckGoVersion(opts.Dir); err != nil {
		return err
	}
	pkgs, err := listPackages(opts.Dir)
	if err != nil {
		return err
	}
	opts.exports = map[string]string{}
	opts.modules = map[string]string{}
	opts.goPackages = map[string]listedPackage{}
	for _, p := range pkgs {
		opts.exports[p.ImportPath] = p.Export
		opts.goPackages[p.ImportPath] = p
		if p.Standard {
			addStdPackage(p.ImportPath)
		}
		if p.Module != nil {
			opts.modules[p.ImportPath] = p.Module.Path
		}
		if !p.DepOnly {
			opts.sourcePkgPath = p.ImportPath
			if opts.PkgPath == "" {
				opts.PkgPath = p.ImportPath
				if p.Module != nil {
					opts.ModulePath = p.Module.Path
				}
			}
		}
	}
	opts.Session.attach(opts)
	return nil
}

// newImporter returns an importer for the dependencies of the package.
//
// It reads the compiler export data that `go list -export` gives (see
// loadPackages), so the Go build cache is reused and no dependency is
// type-checked from source. If no exports are known (the package is not
// in a directory, as in the golden tests), it uses the source importer.
func newImporter(fset *token.FileSet, opts *Options) types.Importer {
	if opts.shared != nil {
		return opts.shared.imp
	}
	if exports := opts.exports; exports != nil {
		return newExportImporter(fset, exports)
	}
	return importer.ForCompiler(fset, "source", nil)
}

// newExportImporter returns an importer that reads the export data files
// in exports, by import path. It looks the map up at each import, so files
// added later are found.
func newExportImporter(fset *token.FileSet, exports map[string]string) types.Importer {
	lookup := func(path string) (io.ReadCloser, error) {
		f, ok := exports[path]
		if !ok || f == "" {
			return nil, fmt.Errorf("no export data for %q", path)
		}
		return os.Open(f)
	}
	return importer.ForCompiler(fset, "gc", lookup)
}

// listedPackage is the output of go list for one package.
type listedPackage struct {
	ImportPath, Export, Dir, Name string
	Imports                       []string
	DepOnly, Standard             bool
	Module                        *struct{ Path string }
}

// listPackages lists the package in dir and its dependencies, with their
// export data files and modules.
func listPackages(dir string) ([]listedPackage, error) {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return nil, err
	}
	cmd := exec.Command("go", "list", "-export", "-deps", "-json=ImportPath,Export,Dir,Name,Imports,DepOnly,Standard,Module", ".")
	cmd.Dir = abs
	// GoFiles reads the files as go build does with cgo off, so the
	// export data is for the same files.
	cmd.Env = append(os.Environ(), "CGO_ENABLED=0")
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return nil, listError(err, stderr.String())
	}
	var pkgs []listedPackage
	dec := json.NewDecoder(bytes.NewReader(out))
	for dec.More() {
		var p listedPackage
		if err := dec.Decode(&p); err != nil {
			return nil, err
		}
		pkgs = append(pkgs, p)
	}
	return pkgs, nil
}

// listError is the error of go list: its output, with no line twice (go
// list can give the error of an import once for the package and once for
// the dependency), or its exit status if it wrote nothing.
func listError(err error, stderr string) error {
	var lines []string
	seen := map[string]bool{}
	for _, l := range strings.Split(strings.TrimSpace(stderr), "\n") {
		if l != "" && !seen[l] {
			seen[l] = true
			lines = append(lines, l)
		}
	}
	if len(lines) == 0 {
		return fmt.Errorf("go list: %v", err)
	}
	return fmt.Errorf("go list: %s", strings.Join(lines, "\n"))
}
