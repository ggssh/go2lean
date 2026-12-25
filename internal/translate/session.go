package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
)

// A Session is what the translations of the packages of one run share, so
// that a dependency is analysed once and not once for each package that
// imports it (issue #369: go2lean needs on a directory of an Argo CD tree
// spent its time in the analysis of the Kubernetes packages, again for each
// package).
//
// What the analysis of a dependency gives is a function of that package and
// of its own dependencies, which are the same for all the packages of one
// module (the build list is the module's), so a session keeps one set of
// results for each module, found by its go.mod file. A package with no
// go.mod file above it shares nothing.
//
// A session is not safe for concurrent use.
type Session struct {
	mods map[string]*sharedDeps
}

// sharedDeps are the results of the analysis of the dependencies, as the
// dep fields of Options are.
type sharedDeps struct {
	depFuncs  map[string]map[string][]int
	depDeep   map[string]map[string]map[int]bool
	depGrow   map[string]map[string]*growth
	depRes    map[string]map[string][]map[int]bool
	depSum    map[string]map[string]*funcSummary
	depPairs  map[string]*shareSums
	depInputs map[string]map[string]bool
	depModels map[string]*depModel
	depFacts  map[factsKey]*depFacts

	// fset and imp read each export file once: imp is an importer that
	// keeps the packages that it has read, and the positions of what it
	// reads are in fset, which all the packages of the module share.
	fset    *token.FileSet
	exports map[string]string
	imp     types.Importer

	// modFiles are the Go files of each module, by the directory of its
	// go.mod file, with their positions in modFset (extwrites.go).
	modFiles map[string][]*ast.File
	modFset  *token.FileSet
}

// NewSession makes a session with nothing analysed yet.
func NewSession() *Session {
	return &Session{mods: map[string]*sharedDeps{}}
}

// attach makes opts use the results of the module of opts.Dir. It does
// nothing if there is no session or no go.mod file.
func (s *Session) attach(opts *Options) {
	if s == nil || opts.Dir == "" {
		return
	}
	root := moduleRoot(opts.Dir)
	if root == "" {
		return
	}
	sh := s.mods[root]
	if sh == nil {
		sh = &sharedDeps{
			depFuncs:  map[string]map[string][]int{},
			depDeep:   map[string]map[string]map[int]bool{},
			depGrow:   map[string]map[string]*growth{},
			depRes:    map[string]map[string][]map[int]bool{},
			depSum:    map[string]map[string]*funcSummary{},
			depPairs:  map[string]*shareSums{},
			depInputs: map[string]map[string]bool{},
			depModels: map[string]*depModel{},
			depFacts:  map[factsKey]*depFacts{},
			fset:      token.NewFileSet(),
			exports:   map[string]string{},
		}
		sh.imp = newExportImporter(sh.fset, sh.exports)
		s.mods[root] = sh
	}
	// The export data of one import path is the same for all the packages
	// of a module, so the first file is kept.
	for path, f := range opts.exports {
		if _, ok := sh.exports[path]; !ok && f != "" {
			sh.exports[path] = f
		}
	}
	opts.shared = sh
	opts.depFuncs, opts.depDeep, opts.depRes = sh.depFuncs, sh.depDeep, sh.depRes
	opts.depSum, opts.depInputs, opts.depModels = sh.depSum, sh.depInputs, sh.depModels
	opts.depPairs, opts.depGrow, opts.depFacts = sh.depPairs, sh.depGrow, sh.depFacts
}

// moduleRoot gives the directory of the go.mod file at or above dir, or "".
func moduleRoot(dir string) string {
	d, err := filepath.Abs(dir)
	if err != nil {
		return ""
	}
	for {
		if st, err := os.Stat(filepath.Join(d, "go.mod")); err == nil && !st.IsDir() {
			return d
		}
		up := filepath.Dir(d)
		if up == d {
			return ""
		}
		d = up
	}
}
