// Package translate translates a Go package into a Lean 4 model.
//
// Each Go function becomes a Lean function in the GoM monad (in GoIO if it
// reads an input: see inputs.go), and each function's contract (its //lean:requires and //lean:ensures comments)
// becomes a Lean definition F.spec. The proofs are in a separate file that
// the translator makes one time; see ProofStub.
//
// The translator never drops Go code that a proof depends on. If it cannot
// translate a construct that a //lean: function uses, it gives an error with
// the source position. Code that no contract reaches is left out, without an
// error, if it cannot be translated (see scope). A package with no contracts
// is strict: each unsupported construct is an error.
package translate

import (
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"path/filepath"
	"sort"
	"strings"
)

// Options control the translation.
type Options struct {
	// Lib translates a copy of a standard library package in std/ into the
	// Go2Lean library: the module Go2Lean.Gen.<Module> and the namespace
	// Go2Lean.<Module>. Only for this repository.
	Lib bool

	// PkgPath is the import path of the package, and ModulePath the path
	// of its Go module. The Lean names of the package come from the path of
	// the package from the root of the module (see PackageNames). Dir sets
	// them with go list. If they are empty, the package is at the root.
	PkgPath, ModulePath string

	// Defect puts a known defect into the translation, to test that the
	// differential test finds it. "lt-as-le" translates < as ≤, and
	// "heap-drop-write" drops each write of the heap. Only for tests.
	Defect string

	// Dir is the directory of the package, used to find its dependencies.
	// Dir sets it. If it is empty, dependencies are type-checked from source.
	Dir string

	// Version is the version of go2lean, for the error messages. If it is
	// empty, the messages say "dev".
	Version string

	// All makes all the code of the package reachable, as if it had no
	// contracts: each unsupported construct is an error. For go2lean needs -all.
	All bool

	// survey says that no proof rests on the result (Needs), so a package
	// with other files with cgo on is accepted.
	survey bool

	// Imported says that another package of the program imports this one.
	// If it has no contracts, it is not strict: it is translated for what
	// the importers reach, and a declaration that does not translate is
	// left out, with the reason, so a use of it is an error in the
	// importer (see depModel; issue #355).
	Imported bool

	// sourcePkgPath is the Go import path of the source package, taken
	// from go list or from the imported package whose source is analysed.
	// It is independent of the caller's Lean layout options.
	sourcePkgPath string

	// exports gives the export data files of the dependencies. A dependency
	// of the package is translated with the exports of the package, which
	// already include all of its own dependencies.
	exports map[string]string

	// modules gives the module path of each dependency, by import path
	// ("" for the standard library). go list fills it with exports.
	modules map[string]string
	// rootModule is the module of the package that the run translates, for a
	// package that it analyses because of that one: ModulePath is the module
	// of the package itself.
	rootModule string
	// source reads the package only for what fmt can call in it (depmodel.go):
	// the code is not prepared for a translation.
	source bool
	// goPackages gives source directories and all imports, including blank imports.
	goPackages map[string]listedPackage
	// settings are the settings of the go command in Dir.
	settings goSettings

	// depFuncs gives the in-out parameters of the functions of the other
	// packages, by import path and then by funcKey of the function (two
	// methods of two types can have one name). It is shared by all the
	// packages of a run, so that a package is analysed once.
	depFuncs map[string]map[string][]int

	// depDeep gives, by import path and then by funcKey of the
	// function, the parameters that the function can write deep (see
	// deepWrites). It is filled with depFuncs.
	depDeep map[string]map[string]map[int]bool

	// depGrow gives, by import path and then by funcKey of the function, what
	// the function does to the length of its slices (see growth). It is filled
	// with depFuncs.
	depGrow map[string]map[string]*growth

	// depRes gives, by import path and then by funcKey of the function,
	// the parameters whose memory each result can share (see
	// findResShares). It is filled with depFuncs.
	depRes map[string]map[string][]map[int]bool

	// depSum gives, by import path and then by funcKey of the function,
	// the summary of the function (see findSummaries). It is filled with
	// depFuncs.
	depSum map[string]map[string]*funcSummary

	// depPairs gives, by import path, the parts of the results of the
	// functions of the other packages that share memory (pairflow.go).
	depPairs map[string]*shareSums

	// depInputs gives, by import path and then by funcKey of the function,
	// whether the function reads an input (see findInputs). It is filled
	// with depFuncs.
	depInputs map[string]map[string]bool

	// depModels gives what the model of each other package of the program
	// has, by import path (see depModelOf). It is shared as depFuncs is.
	depModels map[string]*depModel

	// depFacts gives the facts of each other package of the program
	// (see depFactsOf). It is shared as depFuncs is.
	depFacts map[factsKey]*depFacts

	// Session shares the analysis of the dependencies between the
	// packages of one run that are in one module (issue #369). If it is
	// nil, each package analyses its dependencies again. The output is
	// the same.
	Session *Session
	// shared is the part of the session for the module of Dir.
	shared *sharedDeps
}

// Func is a translated function, for the proof stubs and the differential
// test.
type Func struct {
	Name    string      // Lean name: F, or T.M for a method
	Params  []string    // Lean parameter names, with the receiver first
	Obj     *types.Func // the Go function
	InOut   []int       // the slice parameters that it writes (see findInOut)
	HasLoop bool        // the body has a loop
	Trusted bool        // //lean:trusted: no Lean body, and the contract is an axiom
	// Lifted is the name of the Go function that has the function literal that
	// this function is made from, or "" (closurelift.go). The Go package has
	// no function with this name.
	Lifted string
	// Input: the function reads an input and runs in GoIO (see inputs.go):
	// a run of the model is (F args).run' {}.
	Input bool
	// Heap: the function uses the heap of the marked types and runs in
	// HeapM (see heap.go): a run of the model is (F args).run' {} too.
	Heap bool

	// The contract (F.spec), as Lean terms of the parameters: Pre is the
	// precondition, Post the postcondition as a function of the result
	// (fun result => …), and MayPanic is //lean:may_panic.
	Pre, Post string
	MayPanic  bool
	// Binders are the Lean binders of the parameters (type parameters
	// first), and ResultType the type that the function returns, so that a
	// statement can quantify over the parameters and the result.
	Binders, ResultType string
	// HeapContract: the contract reads the heap (issue #90). Pre and Post
	// then name the heap, and go2lean refute does not decide them.
	HeapContract bool
	// Defs: the //lean:def functions that the contract calls (Lean names).
	Defs []string
	// Cycle has the functions that call each other with this one, for a
	// recursive function (itself too), by their Lean names (recursion.go).
	Cycle []string
	// TypeBinders are the Lean binders of the type parameters of a recursive
	// function, and TypeParams their names ("_" for an instance).
	TypeBinders, TypeParams []string
	// Recurses: the function is recursive, or it reaches a function of the
	// program that is.
	Recurses bool
}

// Result is the translation of one Go package.
type Result struct {
	Names        // the Lean modules and the namespace
	Gen   string // the content of the generated file, <pkg>_gen.lean
	Funcs []Func // the functions, in dependency order

	Package *types.Package
	Structs []*types.TypeName // the struct types, in the order of the model
	Deps    []Dep             // the other packages of the program that it calls
	Systems []string          // the //lean:system functions: S.system is the state machine
	// SystemRuns has, for each of Systems, what the differential test needs
	// to run it in Go.
	SystemRuns []SystemRun
	// Terminating are the systems with //lean:terminates: every execution
	// ends with each goroutine at its end.
	Terminating []string
	// Always are the //lean:always conditions of the systems.
	Always []Always
	// Any are the dynamic types of GoAny (see dyn.go), if the model uses it:
	// the cases that have a value, with the Go type of each. The differential
	// test makes inputs of type any from them.
	Any []AnyCase
	// State reports persistent state across calls, such as mutable globals
	// or imported package state. The differential test runs successive
	// calls from one Mem, as Go does. MemName is its Lean name.
	State   bool
	MemName string
	// Unicode are the models that the code uses whose results depend on the
	// Unicode tables (TargetUnicode); see toolchain.go.
	Unicode []string
	// ExportedVars are the exported package-level variables that the model
	// takes as constants: no package of the module writes them, and the
	// model assumes that no package outside it does (issue #721).
	ExportedVars []string

	// kept and why are what the model has and why it leaves out the
	// others (see depModel).
	kept map[string]bool
	why  map[string]string
	// capTaint gives the functions that can reach a slice expression with
	// an upper bound that can be more than the length (reslice.go).
	capTaint map[string]bool
	// sortTaint gives the functions that can reach a sort with a less or
	// cmp function (sortpanic.go).
	sortTaint map[string]bool
	// recTaint gives the functions that can reach a recursive function
	// (recursion.go).
	recTaint map[string]bool
}

// A Dep is another package of the program that a package calls.
type Dep struct {
	Path string // the import path
	Names
}

// An AnyCase is a case of GoAny: its Lean name and its Go type.
type AnyCase struct {
	Ctor string
	Type types.Type
}

// Error is a translation error at a source position.
type Error struct {
	Pos token.Position
	Msg string

	// Kind is NoModel for a library function, type or variable with no
	// model, OtherModule for a use of a package of another module, and
	// Unsupported for a construct that the translator does not support.
	// Else it is empty.
	Kind string
	// Name is the function, type or variable ("strings.Fields") for
	// NoModel and OtherModule, and the construct ("channels") for
	// Unsupported.
	Name string
	// Issue is the open GitHub issue that adds it, or 0.
	Issue int
	// Rule is, for an Unsupported construct that shares memory, the rule
	// of docs/design/shared-memory.md that would accept the use (RuleAlias
	// and the others, see shared.go). Else it is empty.
	Rule string
	// Cause is, for a cascade, the earlier error of the same function that
	// it follows from: a name that has no value in the model because the
	// statement that sets it did not translate (go2lean needs counts it
	// with its cause). Else it is nil. Only NeedsPackage sets it.
	Cause *Error
}

// The kinds of Error.
const (
	NoModel     = "no-model"
	Unsupported = "unsupported"
	// OtherModule is a use of a package of another module, which go2lean
	// does not translate (issue #78).
	OtherModule = "other-module"
	// Internal is a failure of go2lean itself, not a missing feature.
	Internal = "internal"
)

func (e *Error) Error() string {
	return fmt.Sprintf("%s:%d:%d: %s", filepath.Base(e.Pos.Filename), e.Pos.Line, e.Pos.Column, e.Msg)
}

// Dir translates the Go package in dir. Test files are not read.
func Dir(dir string, opts Options) (*Result, error) {
	srcs, opts, err := Load(dir, opts)
	if err != nil {
		return nil, err
	}
	return Sources(srcs, opts)
}

// Load reads the Go files of the package in dir, and gives the options to
// translate them with Sources, many times: Sources then does not run the go
// command again. go2lean mutate translates each mutant of a package with
// them. The calls of Sources with these options must not run at one time.
func Load(dir string, opts Options) (map[string][]byte, Options, error) {
	srcs, err := readDir(dir)
	if err != nil {
		return nil, opts, err
	}
	opts.Dir = dir
	if err := loadPackages(&opts); err != nil {
		return nil, opts, err
	}
	return srcs, opts, nil
}

// Sources translates one package, given as a map from file name to source.
func Sources(srcs map[string][]byte, opts Options) (res *Result, err error) {
	t, err := check(srcs, opts)
	if err != nil {
		return nil, err
	}
	defer func() {
		if r := recover(); r != nil {
			res, err = nil, t.internalError(r)
		}
	}()
	return t.run()
}

// internalError makes the error for a panic of the translator: the position
// of the declaration that it translated, and the reason.
func (t *translator) internalError(r any) error {
	where := ""
	if t.cur != nil {
		where = " at " + t.fset.Position(t.cur.Pos()).String()
	}
	return fmt.Errorf("internal error%s: %v (a bug of go2lean: please open an issue)", where, r)
}

// typesPath gives the path that the type checker gives the package. The
// package's own functions and types have it, and the translator tells the
// ones of the standard library by their path: with the name of the package
// as its path, a method As of a local package errors was errors.As (issue
// #841). So it is the import path. The go command does not build a package of
// a module that has the path of a package of the standard library. If the
// import path is not known, it is the name of the package, or, for a name
// that is a path of the standard library, a path that no package has.
func typesPath(sourcePath, pkgName string) string {
	switch {
	case sourcePath != "":
		return sourcePath
	case isStdPath(pkgName):
		return "local.invalid/" + pkgName
	}
	return pkgName
}

// checkTypes type-checks the package. The reader of export data panics on
// the export data of a newer Go; that panic is an error that says how to
// fix it.
func checkTypes(conf *types.Config, pkgPath string, fset *token.FileSet, files []*ast.File, info *types.Info, dir string) (pkg *types.Package, err error) {
	defer func() {
		if r := recover(); r != nil {
			if !strings.Contains(fmt.Sprint(r), "export data") {
				panic(r)
			}
			pkg, err = nil, exportDataError(r, dir)
		}
	}()
	return conf.Check(pkgPath, fset, files, info)
}

// check parses and type-checks one package and makes a translator for it.
func check(srcs map[string][]byte, opts Options) (*translator, error) {
	if opts.exports == nil && opts.Dir != "" {
		if err := loadPackages(&opts); err != nil {
			return nil, err
		}
	}
	fset := token.NewFileSet()
	if opts.shared != nil {
		fset = opts.shared.fset
	}
	names := make([]string, 0, len(srcs))
	for n := range srcs {
		names = append(names, n)
	}
	sort.Strings(names)
	var files []*ast.File
	pkgName := ""
	for _, n := range names {
		f, err := parser.ParseFile(fset, n, srcs[n], parser.ParseComments)
		if err != nil {
			return nil, err
		}
		files = append(files, f)
		pkgName = f.Name.Name
	}
	// The contract built-ins (forall, exists, ==>, old, perm) are rewritten
	// to calls of these functions, so that go/types can check contracts.
	bf, err := parser.ParseFile(fset, builtinsFile, "package "+pkgName+"\n"+contractBuiltins, 0)
	if err != nil {
		return nil, err
	}
	files = append(files, bf)
	newInfo := func() *types.Info {
		return &types.Info{
			Types:  map[ast.Expr]types.TypeAndValue{},
			Defs:   map[*ast.Ident]types.Object{},
			Uses:   map[*ast.Ident]types.Object{},
			Scopes: map[ast.Node]*types.Scope{},

			Selections: map[*ast.SelectorExpr]*types.Selection{},
			Instances:  map[*ast.Ident]types.Instance{},
			Implicits:  map[ast.Node]types.Object{},
		}
	}
	info := newInfo()
	pkgPath := typesPath(opts.sourcePkgPath, pkgName)
	conf := types.Config{Importer: newImporter(fset, &opts)}
	pkg, err := checkTypes(&conf, pkgPath, fset, files, info, opts.Dir)
	if err != nil {
		return nil, err
	}
	// Function literals that change the variables around them, and that the
	// code only calls, become functions (closurelift.go).
	var lifted map[string]*liftedFunc
	if l := liftClosures(fset, pkg, info, files, srcs); l != nil {
		liftedInfo := newInfo()
		liftedConf := conf
		liftedConf.DisableUnusedImportCheck = true
		if liftedPkg, err := checkTypes(&liftedConf, pkgPath, fset, l.files, liftedInfo, opts.Dir); err == nil && l.sameLifted(fset, liftedPkg, liftedInfo, pkg, info) {
			pkg, info, files, lifted = liftedPkg, liftedInfo, l.files, l.funcs
		}
	}
	// Lower immediate field access before any reflection handles or alias
	// information are observed. A second Go type check validates the exact
	// field selection and scalar conversions introduced by the lowering.
	if opts.source {
	} else if undo := lowerLocalReflectFields(pkg, info, files, opts.sourcePkgPath); undo != nil {
		loweredInfo := newInfo()
		loweredConf := conf
		loweredConf.DisableUnusedImportCheck = true
		if loweredPkg, err := checkTypes(&loweredConf, pkgPath, fset, files, loweredInfo, opts.Dir); err == nil {
			pkg, info = loweredPkg, loweredInfo
		} else {
			undo()
		}
	}
	if opts.depFuncs == nil {
		opts.depFuncs = map[string]map[string][]int{}
	}
	if opts.depDeep == nil {
		opts.depDeep = map[string]map[string]map[int]bool{}
	}
	if opts.depGrow == nil {
		opts.depGrow = map[string]map[string]*growth{}
	}
	if opts.depRes == nil {
		opts.depRes = map[string]map[string][]map[int]bool{}
	}
	if opts.depSum == nil {
		opts.depSum = map[string]map[string]*funcSummary{}
	}
	if opts.depPairs == nil {
		opts.depPairs = map[string]*shareSums{}
	}
	if opts.depInputs == nil {
		opts.depInputs = map[string]map[string]bool{}
	}
	if opts.depModels == nil {
		opts.depModels = map[string]*depModel{}
	}
	if opts.depFacts == nil {
		opts.depFacts = map[factsKey]*depFacts{}
	}
	t := &translator{
		csv:     newCsvInfo(),
		json:    newJsonInfo(),
		flagMut: newFlagMutInfo(),
		fset:    fset,
		files:   files,
		pkg:     pkg,
		info:    info,
		opts:    opts,
		used:    map[*ast.CommentGroup]bool{},
		lifted:  lifted,

		goVersion: opts.goVersion(),
	}
	if opts.source {
		return t, nil
	}
	// The types marked //lean:heap (issue #90): a pointer to one is an
	// address, which no rule of the value model follows.
	t.markHeapTypes()
	// Aliases to a known place become the place (issue #86), before any
	// analysis of the package.
	t.rewriteAliases()
	// A range over slices.All(s) and the like is the loop over s (seqrange.go).
	t.rewriteSeqRanges()
	return t, nil
}

// goVersion gives the Go version of the module of the package ("go1.21"), or
// "" if it is not known. go list gives 1.16 for a module with no go line.
func (o *Options) goVersion() string {
	m := o.goPackages[o.sourcePkgPath].Module
	if m == nil {
		return ""
	}
	return "go" + m.GoVersion
}

type translator struct {
	nilFacts   *nilFacts              // the slices that s == nil has a model for (slicenil.go)
	comp       map[*types.Func]int    // the strongly connected set of calls of each function (findCycles)
	lifted     map[string]*liftedFunc // the functions made from function literals (closurelift.go)
	stdBuild   map[string]stdBuild    // the result of stdBuilds, once computed
	urlLimit   *string                // the result of urlLimitIn, once computed
	setGODEBUG *string                // the result of changesGODEBUG, once computed
	json       *jsonInfo              // the calls of encoding/json that the model has (json.go)
	flagMut    *flagMutInfo           // the registrations and Parse of local flag sets that the model has (flagset.go)
	csv        *csvInfo               // the idioms of encoding/csv (csv.go)
	// flagSiteList and flagUseMap are the facts of flagcheck.go, once computed.
	flagSiteList *[]flagSite
	flagUseMap   map[types.Object][]flagUse
	// fmtTypes are the named types of the program that fmt can print (fmtformat.go).
	fmtTypes *[]*types.Named
	// fmtMethodTypes are the types of methodTypes, once computed.
	fmtMethodTypes *[]methodType
	// handOut are the functions of findHandOut.
	handOut map[*types.Func]flow
	// implementersOf are the results of implementers.
	implementersOf map[implementersKey][]methodType
	// depImplementersOf has the results of depImplementers, and ifaceKeys those
	// of ifaceKey; ifaceIDs is ifaceKeys with the ids of the methods.
	depImplementersOf map[string][]depImplementer
	ifaceKeys         map[*types.Interface]string
	ifaceIDs          map[*types.Interface]string
	// localTypes are the types of other packages that this one does not see
	// (depLocalTypes), once computed.
	localTypes *[]localType
	// panics has the answers of canPanic, and varies those of textVaries.
	panics map[*types.Func]*string
	varies map[*types.Func]*string
	// varWrites is the result of findVarWrites, once computed.
	varWrites map[*types.Var]string
	// localUse is the result of localUses, and stdErrWrites the one of
	// programWritesStd, once computed.
	localUse     map[types.Object]*localUse
	fmtOrigin    ast.Expr // the expression with unknown values of an argument of a print (originText)
	stdErrWrites *stdWrites
	// trustedBody: checkFmtHooks checks the body of a function with //lean:trusted.
	trustedBody bool
	// nodeParents has the node around each node of the declaration nodeDecl
	// (nodeParent, fmtlast.go).
	nodeParents map[ast.Node]ast.Node
	nodeDecl    ast.Decl
	// errCallEffect is the result of errorCallEffect, once computed.
	errCallEffect *string
	// pkgImports are the results of importsOf, by import path.
	pkgImports map[string][]*types.Package
	fmtWhy     string
	fmtDecls   map[types.Object]*ast.FuncDecl
	fmtPure    map[*types.Func]*purity
	// fmtNoIface makes a call of a method of an interface, and a print of a
	// value that can hold an interface, impure: set when the purity is for
	// another package, which can see types that this one does not
	// (depPurity).
	fmtNoIface bool
	// fmtStack is the functions whose purity is being decided, outermost
	// first, and fmtShrink tells if the call that is being checked is an
	// Error call on an error field of the receiver (fmtpure.go).
	fmtStack  []*types.Func
	fmtShrink bool
	// genText is the Lean text of the declarations, for needs (needs.go).
	genText string
	// sortTaint is the set of the functions of the package that reach a
	// sort with a less or cmp function (sortpanic.go), once it is computed.
	sortTaint map[types.Object]bool
	// declNodes, declUsers and declDepUses are the declarations of the
	// package and their uses (declGraph in reslice.go).
	declNodes   map[types.Object]ast.Node
	declUsers   map[types.Object][]types.Object
	declDepUses map[types.Object][]types.Object
	// rec gives the cycle of each recursive function of the package, and
	// recTaint the functions that reach one, once computed (recursion.go).
	rec      map[*types.Func]*recCycle
	recTaint map[types.Object]bool
	// capTaint is the set of the functions of the package that reach a
	// reslice (reslice.go), once it is computed.
	capTaint map[types.Object]bool
	// capByName gives the methods of the package by name.
	capByName      map[string][]types.Object
	capTypeMethods map[types.Object][]types.Object
	fset           *token.FileSet
	files          []*ast.File
	pkg            *types.Package
	info           *types.Info
	opts           Options
	// always are the //lean:always conditions of the systems (system.go).
	always  []Always
	sysRuns []SystemRun // the systems, for the differential test
	// The function literals of the systems, the functions of the package,
	// and the variables that are shared memory (sysshared.go).
	sysLits     map[*ast.FuncLit]*ast.FuncDecl
	sysLitOf    map[*ast.FuncDecl]*ast.FuncLit
	sysByObj    map[types.Object]*ast.FuncDecl
	sysCells    map[types.Object]bool
	sysAssigned map[types.Object]bool
	sysFlat     map[types.Object]bool // struct variables with one local for each field
	sysGiven    map[types.Object]bool // the variables that a goroutine gets: a capture, or a slice or a map in a go statement
	sysParamObj map[types.Object]bool // the parameters of the functions of a system
	sysStrings  map[string]int        // the number of each string constant
	errs        []*Error
	cur         ast.Node                   // the declaration that is translated now, for internal errors
	scope       *scope                     // which declarations must be translated
	used        map[*ast.CommentGroup]bool // //lean: comment groups that were read

	funcNames map[string]bool // package-level function names

	// backwardRanges are direct ranges over slices.Backward after rewriting.
	backwardRanges map[*ast.RangeStmt]bool

	// shared are the facts about each function body that the rules of
	// shared memory use (see shared.go).
	shared map[*ast.FuncDecl]*sharedFacts
	// aliasChecks are the reads of a place that rewriteAliases puts where
	// an alias was declared, so that the model panics where Go panics. They
	// copy nothing.
	aliasChecks map[ast.Stmt]bool
	// aliasRule gives, for an alias that rewriteAliases does not rewrite,
	// the rule of shared memory that would accept it.
	aliasRule map[*types.Var]string
	// shareSums are the parts of the results of each function of the package
	// that share memory, pkgPairs the pairs of the variables of the package,
	// and ifaceNames the methods of the interfaces (pairflow.go).
	shareSums  *shareSums
	pkgPairs   shareState
	ifaceNames map[string]bool
	// aliasPlace gives the place of each alias that rewriteAliases
	// rewrote, as text, for the error of a contract that names the alias.
	aliasPlace map[types.Object]string

	// sortTypes are the named slice types with Len, Less and Swap in the
	// standard form, for sort.Sort and sort.Stable (see sorttype.go).
	sortTypes      map[*types.TypeName]*sortType
	sortLessActive map[*sortType]bool

	// goVersion is the Go version of the module ("go1.24"), or "".
	goVersion string

	// typeSubst and monoSuffix are the instance of a generic function with
	// union constraints that is translated now (see mono.go).
	typeSubst  map[*types.TypeParam]types.Type
	monoSuffix string

	// pkgVarNames are the package-level variables that no function changes:
	// constants in the model, with their Lean names.
	pkgVarNames map[types.Object]string
	// extWrites are the variables of the package that another package of
	// the module can write, with the place (extwrites.go, issue #721).
	extWrites map[string]extWrite

	// sentinels are the package-level variables with an errors.New value
	// (see errors.go).
	sentinels map[types.Object]bool

	// initWritten are the package-level variables that an init function
	// writes, and initSpecs their declarations: their values are the
	// result of the init functions (see vars.go).
	initWritten map[types.Object]bool
	initSpecs   []*ast.ValueSpec

	// impls gives, for each interface of the package, the struct types of
	// the package that implement it. See interfaceDecl.
	impls      map[*types.TypeName][]*types.TypeName
	dispatched map[string]bool

	// selfTypes has the results of containsItself.
	selfTypes map[types.Type]bool
	// usesAny is set when the translation needs the type GoAny (see dyn.go);
	// noAny makes `any` an error: in a struct or a named type, where GoAny
	// (which has a case for each struct) cannot be used.
	usesAny, noAny bool
	// anyStructs and anyNamed are the struct types and the named types of the package that
	// translated, in this order: GoAny has a case for each (see anyCases).
	anyStructs, anyNamed []*types.TypeName

	// ns is the type whose namespace Lean opens in the declaration that is
	// translated now: the struct of a structure, the receiver of a method
	// (see qualified).
	ns *types.Named

	deps map[string]*types.Package // the other packages that are used, by import path
	libs map[string]bool           // Lean modules of the packages in std/ that are used

	// inout gives, for each function, the indexes of its slice parameters
	// that it writes. The Lean function returns their final values after
	// its results. See findInOut.
	inout map[*types.Func][]int
	// paramUses is what each function can do with the memory of its
	// parameters (trustedbody.go), if the package has a trusted function.
	paramUses map[*types.Func][]memUse
	otherPtrs map[types.Type][]*types.TypeName // otherPointers (trustedstate.go)
	// openMethods is of opensMethod.
	openMethods map[string][]types.Type
	// marked are the types of markedTypes, progImports the packages of
	// programImports, and methodsNamed the methods of namedMethods, once
	// computed.
	marked       *[]*types.TypeName
	progImports  *[]*types.Package
	methodsNamed map[string][]*types.Func
	// held has the results of heldOf, and fmtMethodsOf those of fmtMethods.
	held         map[types.Type]*typeHeld
	fmtMethodsOf map[types.Type][]*types.Selection
	// asked gets the functions whose uses the body that findParamUses runs
	// asks for, and nil if it asks for those of each method. allUses has the
	// uses of all the methods (methodUses).
	asked    map[*types.Func]bool
	allUses  map[bool]memUse
	bodyRuns int // the bodies that findParamUses ran, for the tests
	// importsLeak is the result of importsLeaky, once computed.
	importsLeak *bool
	// stateUses is what each function can do to the state (trustedstate.go),
	// for the trusted functions and for the packages that import this one.
	stateUses map[*types.Func]*stateUse
	// embedFields are the types of the embedded fields of the package (embeds).
	embedFields map[types.Object]bool
	// memErrors is the result of ownMemError, or nil before it ran.
	memErrors *bool
	// madeErrors is the result of makesErrors, or nil before it ran.
	madeErrors *bool
	// callsOnly tells for each function which of its parameters it only calls
	// before it returns (onlyCalls).
	callsOnly map[*types.Func][]bool

	// deepOut gives, for each function of the package, the parameters
	// through whose own slices, maps or pointers the function can write.
	// See deepWrites.
	deepOut map[*types.Func]map[int]bool

	// growth gives, for each function of the package, what it does to the
	// length of the slices of its parameters. See findGrowth.
	growth map[*types.Func]*growth

	// resShares gives, for each function of the package and each of its
	// results, the parameters whose memory the result can share. See
	// findResShares.
	resShares map[*types.Func][]map[int]bool

	// sums gives the summary of each function of the package: the
	// parameters that it can keep after the call. See findSummaries.
	sums map[*types.Func]*funcSummary

	// appendRet gives, for each append function, the index of its slice
	// parameter (see appendret.go).
	appendRet map[*types.Func]int
	// appendWrites: the append functions that append to their parameter
	// before they return it (issue #121).
	appendWrites map[*types.Func]bool

	// inputs are the functions of the package that read an input and run
	// in GoIO (see inputs.go).
	inputs map[*types.Func]bool

	// heapFuncs are the functions of the package that run in HeapM (see
	// heap.go). heapValue is set while the translator makes the value of a
	// new node, where a value of a marked type is permitted.
	heapFuncs    map[*types.Func]bool
	packageViews map[string]packageView
	packageSlots map[packageSlot]string
	syncFuncs    map[*types.Func]ast.Node
	// heapEff is the effect of each function of the heap (the default
	// frame), and heapStores the marked types of the package, in the order
	// of the stores of Mem.
	heapEff    map[*types.Func]*heapEffect
	heapStores []*types.TypeName
	// leanDefs are the functions with //lean:def: Lean definitions that a
	// contract can call (defs.go).
	leanDefs  map[*types.Func]*leanDef
	heapValue int

	// stateVars are the package-level variables that a function changes
	// (issue #134, pkgstate.go), with their fields of Mem; stateOrder has
	// them in the order of the source, and stateInit gives the initial
	// value of each field (initSection).
	stateVars  map[types.Object]string
	stateOrder []types.Object
	stateInit  map[types.Object]string
	// stateRejected are the declarations of variables that change that
	// findStateVars rejected: pkgVars gives no second error.
	stateRejected map[*ast.ValueSpec]bool
}

const builtinsFile = "lean_contracts.go"

const contractBuiltins = `
func lean_length(p any) int           { return 0 }
func lean_forall(f any) bool          { return true }
func lean_exists(f any) bool          { return true }
func lean_implies(a, b bool) bool     { return true }
func lean_old[T any](x T) T           { return x }
func lean_perm[T any](a, b []T) bool  { return true }
func lean_has[K comparable, V any](m map[K]V, k K) bool { return true }
func lean_iterations() int { return 0 }
func lean_entry[T any](x T) T { return x }
func lean_decimal(s string) int { return 0 }
func lean_returns(call any) bool { return true }
`

// stdModel is the Lean model of a Go standard library function (see
// lean/Go2Lean/Std.lean, lean/Go2Lean/Strings.lean,
// lean/Go2Lean/StringsMore.lean and lean/Go2Lean/Bytes.lean).
type stdModel struct {
	lean   string // the Lean function
	inout  []int  // the slice arguments that it writes
	noKeep bool   // the call does not retain any argument

	// contract is the Lean function that a contract uses for a call, with
	// string or []byte arguments and one result. Empty: contracts cannot
	// call it.
	contract string

	// variadic: the Lean function takes the arguments of the ... parameter
	// as one slice.
	variadic bool

	// appendArg: the result can share memory with argument 0, as the result
	// of append. The caller must write v = F(v, …) (see appendret.go).
	appendArg bool

	// alias: in Go the result shares memory with a slice argument (a
	// subslice, such as the result of bytes.TrimSpace). The model gives a
	// copy, so the rules of a slice expression apply (see checkAliasing).
	alias bool
	// The translation of a package in std/ (see lib.go).
	lib       string // its Lean module
	appendRet bool   // an append function on its first parameter (see appendret.go)

	// lessSlice: sort.Slice and sort.SliceStable. The call takes a slice
	// and a less function that reads the slice (see lessLit).
	lessSlice bool
	// sortIface: sort.Sort, sort.Stable and sort.IsSorted. The call takes
	// T(x) for a slice variable x and a sort type T, sort.IntSlice(x),
	// sort.StringSlice(x) or sort.Reverse of one of these (see sorttype.go).
	sortIface bool
	// seq: slices.Collect and slices.Sorted. The argument must be a call of
	// one of the functions of the map, which gives the model, and the model
	// takes the argument of that call (see seqCall).
	seq map[string]string
}

// stdModels are the standard library functions that have a Lean model.
var stdModels = map[string]stdModel{
	"sort.Ints":                        {lean: "Std.sortInts", inout: []int{0}},
	"unicode/utf16.DecodeRune":         {lean: "Std.utf16DecodeRune"},
	"math/big.NewInt":                  {lean: "Std.bigNewInt"},
	"math/big.Int.Set":                 {lean: "Std.bigIntSet", inout: []int{0}},
	"math/big.Int.SetInt64":            {lean: "Std.bigIntSetInt64", inout: []int{0}},
	"math/big.Int.Abs":                 {lean: "Std.bigIntAbs", inout: []int{0}},
	"math/big.Int.Add":                 {lean: "Std.bigIntAdd", inout: []int{0}},
	"math/big.Int.Sub":                 {lean: "Std.bigIntSub", inout: []int{0}},
	"math/big.Int.Mul":                 {lean: "Std.bigIntMul", inout: []int{0}},
	"math/big.Int.Div":                 {lean: "Std.bigIntDiv", inout: []int{0}},
	"math/big.Int.DivMod":              {lean: "Std.bigIntDivMod", inout: []int{0, 3}},
	"math/big.Int.Sign":                {lean: "Std.bigIntSign"},
	"math/big.Int.Cmp":                 {lean: "Std.bigIntCmp"},
	"math/big.Int.IsInt64":             {lean: "Std.bigIntIsInt64"},
	"math/big.Int.Int64":               {lean: "Std.bigIntInt64"},
	"math/big.Int.String":              {lean: "Std.bigIntString"},
	"html.EscapeString":                {lean: "Std.htmlEscapeString"},
	"net/http.CanonicalHeaderKey":      {lean: "Std.httpCanonicalHeaderKey"},
	"strings.Split":                    {lean: "Std.stringsSplit", contract: "Strings.splitSlice"},
	"strings.SplitN":                   {lean: "Std.stringsSplitN"},
	"strings.HasPrefix":                {lean: "Std.stringsHasPrefix", contract: "Strings.hasPrefix"},
	"strings.Index":                    {lean: "Std.stringsIndex", contract: "Strings.indexGo"},
	"strings.IndexByte":                {lean: "Std.stringsIndexByte"},
	"strings.IndexRune":                {lean: "Std.stringsIndexRune"},
	"strings.ContainsRune":             {lean: "Std.stringsContainsRune"},
	"strings.IndexAny":                 {lean: "Std.stringsIndexAny"},
	"strings.ContainsAny":              {lean: "Std.stringsContainsAny"},
	"strings.LastIndexAny":             {lean: "Std.stringsLastIndexAny"},
	"strings.LastIndexByte":            {lean: "Std.stringsLastIndexByte"},
	"strings.Compare":                  {lean: "Std.stringsCompare"},
	"strings.Clone":                    {lean: "Std.stringsClone"},
	"strings.CutPrefix":                {lean: "Std.stringsCutPrefix"},
	"strings.CutSuffix":                {lean: "Std.stringsCutSuffix"},
	"bytes.IndexRune":                  {lean: "Std.bytesIndexRune"},
	"bytes.ContainsRune":               {lean: "Std.bytesContainsRune"},
	"bytes.IndexAny":                   {lean: "Std.bytesIndexAny"},
	"bytes.ContainsAny":                {lean: "Std.bytesContainsAny"},
	"bytes.LastIndexAny":               {lean: "Std.bytesLastIndexAny"},
	"bytes.LastIndexByte":              {lean: "Std.bytesLastIndexByte"},
	"strings.LastIndex":                {lean: "Std.stringsLastIndex", contract: "Strings.lastIndexGo"},
	"strings.Count":                    {lean: "Std.stringsCount", contract: "Strings.countGo"},
	"strings.Cut":                      {lean: "Std.stringsCut"},
	"strings.Contains":                 {lean: "Std.stringsContains", contract: "Strings.contains"},
	"strings.HasSuffix":                {lean: "Std.stringsHasSuffix", contract: "Strings.hasSuffix"},
	"strings.TrimPrefix":               {lean: "Std.stringsTrimPrefix", contract: "Strings.trimPrefix"},
	"strings.TrimSuffix":               {lean: "Std.stringsTrimSuffix", contract: "Strings.trimSuffix"},
	"strings.TrimSpace":                {lean: "Std.stringsTrimSpace", contract: "Strings.trimSpace"},
	"strings.Trim":                     {lean: "Std.stringsTrim", contract: "Strings.trim"},
	"strings.TrimLeft":                 {lean: "Std.stringsTrimLeft", contract: "Strings.trimLeft"},
	"strings.TrimRight":                {lean: "Std.stringsTrimRight", contract: "Strings.trimRight"},
	"strings.ToLower":                  {lean: "Std.stringsToLower", contract: "Strings.toLower"},
	"strings.ToUpper":                  {lean: "Std.stringsToUpper", contract: "Strings.toUpper"},
	"strings.EqualFold":                {lean: "Std.stringsEqualFold", contract: "Strings.equalFold"},
	"strings.Fields":                   {lean: "Std.stringsFields", contract: "Strings.fieldsSlice"},
	"strings.ToValidUTF8":              {lean: "Std.stringsToValidUTF8", contract: "Strings.toValidUTF8"},
	"strings.Join":                     {lean: "Std.stringsJoin"},
	"strings.Replace":                  {lean: "Std.stringsReplace"},
	"strings.ReplaceAll":               {lean: "Std.stringsReplaceAll", contract: "Strings.replaceAll"},
	"strings.Repeat":                   {lean: "Std.stringsRepeat"},
	"strings.NewReplacer":              {lean: "Std.stringsNewReplacer", variadic: true},
	"strconv.ParseUint":                {lean: "Std.strconvParseUint"},
	"strconv.ParseInt":                 {lean: "Std.strconvParseInt"},
	"strconv.ParseBool":                {lean: "Std.strconvParseBool"},
	"strconv.Atoi":                     {lean: "Std.strconvAtoi"},
	"strconv.Itoa":                     {lean: "Std.strconvItoa"},
	"strconv.FormatInt":                {lean: "Std.strconvFormatInt"},
	"strconv.FormatUint":               {lean: "Std.strconvFormatUint"},
	"strconv.FormatBool":               {lean: "Std.strconvFormatBool"},
	"strconv.AppendInt":                {lean: "Std.strconvAppendInt", appendArg: true},
	"strconv.AppendUint":               {lean: "Std.strconvAppendUint", appendArg: true},
	"strconv.AppendBool":               {lean: "Std.strconvAppendBool", appendArg: true},
	"strconv.Quote":                    {lean: "Std.strconvQuote", contract: "Strconv.quoteGo"},
	"strconv.QuoteToASCII":             {lean: "Std.strconvQuoteToASCII"},
	"strconv.QuoteToGraphic":           {lean: "Std.strconvQuoteToGraphic"},
	"strconv.QuoteRune":                {lean: "Std.strconvQuoteRune"},
	"strconv.QuoteRuneToASCII":         {lean: "Std.strconvQuoteRuneToASCII"},
	"strconv.QuoteRuneToGraphic":       {lean: "Std.strconvQuoteRuneToGraphic"},
	"strconv.AppendQuote":              {lean: "Std.strconvAppendQuote", appendArg: true},
	"strconv.AppendQuoteToASCII":       {lean: "Std.strconvAppendQuoteToASCII", appendArg: true},
	"strconv.AppendQuoteToGraphic":     {lean: "Std.strconvAppendQuoteToGraphic", appendArg: true},
	"strconv.AppendQuoteRune":          {lean: "Std.strconvAppendQuoteRune", appendArg: true},
	"strconv.AppendQuoteRuneToASCII":   {lean: "Std.strconvAppendQuoteRuneToASCII", appendArg: true},
	"strconv.AppendQuoteRuneToGraphic": {lean: "Std.strconvAppendQuoteRuneToGraphic", appendArg: true},
	"strconv.QuotedPrefix":             {lean: "Std.strconvQuotedPrefix"},
	"strconv.IsPrint":                  {lean: LibRoot + ".Unicode.IsPrint", lib: "Unicode"},
	"strconv.IsGraphic":                {lean: LibRoot + ".Unicode.IsGraphic", lib: "Unicode"},
	"strconv.Unquote":                  {lean: "Std.strconvUnquote"},
	"strconv.UnquoteChar":              {lean: "Std.strconvUnquoteChar"},
	"strconv.CanBackquote":             {lean: "Std.strconvCanBackquote"},
	"sort.Strings":                     {lean: "Std.slicesSort", inout: []int{0}},
	"slices.Sort":                      {lean: "Std.slicesSort", inout: []int{0}},
	"slices.Contains":                  {lean: "Std.slicesContains"},
	"slices.Index":                     {lean: "Std.slicesIndex"},
	"slices.Equal":                     {lean: "Std.slicesEqual"},
	"slices.Clone":                     {lean: "Std.slicesClone"},
	"slices.Reverse":                   {lean: "Std.slicesReverse", inout: []int{0}},
	"slices.Insert":                    {lean: "Std.slicesInsert", variadic: true, appendArg: true},
	"slices.Delete":                    {lean: "Std.slicesDelete", appendArg: true},
	"slices.Compact":                   {lean: "Std.slicesCompact", appendArg: true},
	"slices.Max":                       {lean: "Std.slicesMax"},
	"slices.Min":                       {lean: "Std.slicesMin"},
	"slices.IsSorted":                  {lean: "Std.slicesIsSorted"},
	"slices.BinarySearch":              {lean: "Std.slicesBinarySearch"},
	"slices.Compare":                   {lean: "Std.slicesCompare"},
	"slices.Concat":                    {lean: "Std.slicesConcat", variadic: true},
	"slices.Repeat":                    {lean: "Std.slicesRepeat"},
	"sort.IntsAreSorted":               {lean: "Std.slicesIsSorted"},
	"sort.StringsAreSorted":            {lean: "Std.slicesIsSorted"},
	"sort.SearchInts":                  {lean: "Std.sortSearchOrd"},
	"sort.SearchStrings":               {lean: "Std.sortSearchOrd"},
	"maps.Clone":                       {lean: "Std.mapsClone"},
	"maps.Copy":                        {lean: "Std.mapsCopy", inout: []int{0}},
	"maps.Equal":                       {lean: "Std.mapsEqual"},
	"maps.EqualFunc":                   {lean: "Std.mapsEqualFunc"},
	"maps.DeleteFunc":                  {lean: "Std.mapsDeleteFunc", inout: []int{0}},
	"cmp.Compare":                      {lean: "Std.cmpCompare"},
	"sort.Slice":                       {lean: "Std.sortSlice", inout: []int{0}, lessSlice: true},
	"sort.SliceStable":                 {lean: "Std.sortSliceStable", inout: []int{0}, lessSlice: true},
	"sort.Sort":                        {lean: "Std.sortSlice", inout: []int{0}, sortIface: true},
	"sort.Stable":                      {lean: "Std.sortSliceStable", inout: []int{0}, sortIface: true},
	"sort.IsSorted":                    {lean: "Std.sortSliceIsSorted", sortIface: true},
	"slices.Collect": {lean: "slices.Collect", seq: map[string]string{
		"maps.Keys": "Std.mapsKeysCollect", "maps.Values": "Std.mapsValuesCollect", "slices.Values": "Std.slicesClone"}},
	"slices.Sorted": {lean: "slices.Sorted", seq: map[string]string{
		"maps.Keys": "Std.mapsKeysSorted", "maps.Values": "Std.mapsValuesSorted", "slices.Values": "Std.slicesSort"}},
	"slices.SortedFunc": {lean: "slices.SortedFunc", seq: map[string]string{
		"maps.Keys": "Std.mapsKeysSortedFunc", "maps.Values": "Std.mapsValuesSortedFunc", "slices.Values": "Std.slicesSortFunc"}},
	"slices.SortedStableFunc": {lean: "slices.SortedStableFunc", seq: map[string]string{
		"maps.Keys": "Std.mapsKeysSortedFunc", "maps.Values": "Std.mapsValuesSortedFunc", "slices.Values": "Std.slicesSortStableFunc"}},
	"slices.SortFunc":         {lean: "Std.slicesSortFunc", inout: []int{0}},
	"slices.SortStableFunc":   {lean: "Std.slicesSortStableFunc", inout: []int{0}},
	"sort.Search":             {lean: "Std.sortSearch"},
	"slices.IndexFunc":        {lean: "Std.slicesIndexFunc"},
	"slices.ContainsFunc":     {lean: "Std.slicesContainsFunc"},
	"slices.DeleteFunc":       {lean: "Std.slicesDeleteFunc", appendArg: true},
	"slices.MaxFunc":          {lean: "Std.slicesMaxFunc"},
	"slices.MinFunc":          {lean: "Std.slicesMinFunc"},
	"slices.IsSortedFunc":     {lean: "Std.slicesIsSortedFunc"},
	"slices.EqualFunc":        {lean: "Std.slicesEqualFunc"},
	"slices.CompareFunc":      {lean: "Std.slicesCompareFunc"},
	"slices.CompactFunc":      {lean: "Std.slicesCompactFunc", appendArg: true},
	"slices.BinarySearchFunc": {lean: "Std.slicesBinarySearchFunc"},
	"sort.SliceIsSorted":      {lean: "Std.sortSliceIsSorted", lessSlice: true},
	"sort.Find":               {lean: "Std.sortFind"},
	"slices.Replace":          {lean: "Std.slicesReplace", variadic: true, appendArg: true},
	"slices.Clip":             {lean: "Std.slicesClip", alias: true},
	"slices.Grow":             {lean: "Std.slicesGrow", appendArg: true},
	"cmp.Less":                {lean: "Std.cmpLess"},
	"cmp.Or":                  {lean: "Std.cmpOr", variadic: true},
	"strings.IndexFunc":       {lean: "Std.stringsIndexFunc"},
	"strings.LastIndexFunc":   {lean: "Std.stringsLastIndexFunc"},
	"strings.TrimLeftFunc":    {lean: "Std.stringsTrimLeftFunc"},
	"strings.TrimRightFunc":   {lean: "Std.stringsTrimRightFunc"},
	"strings.TrimFunc":        {lean: "Std.stringsTrimFunc"},
	"strings.Map":             {lean: "Std.stringsMap"},
	"strings.FieldsFunc":      {lean: "Std.stringsFieldsFunc"},

	"bytes.Equal":           {lean: "Std.bytesEqual", contract: "Bytes.equal"},
	"bytes.Compare":         {lean: "Std.bytesCompare", contract: "Bytes.compare"},
	"bytes.HasPrefix":       {lean: "Std.bytesHasPrefix", contract: "Bytes.hasPrefix"},
	"bytes.HasSuffix":       {lean: "Std.bytesHasSuffix", contract: "Bytes.hasSuffix"},
	"bytes.Contains":        {lean: "Std.bytesContains", contract: "Bytes.contains"},
	"bytes.Index":           {lean: "Std.bytesIndex", contract: "Bytes.index"},
	"bytes.LastIndex":       {lean: "Std.bytesLastIndex", contract: "Bytes.lastIndex"},
	"bytes.IndexByte":       {lean: "Std.bytesIndexByte"},
	"bytes.Count":           {lean: "Std.bytesCount", contract: "Bytes.count"},
	"bytes.EqualFold":       {lean: "Std.bytesEqualFold", contract: "Bytes.equalFold"},
	"bytes.TrimSpace":       {lean: "Std.bytesTrimSpace", contract: "Bytes.trimSpace", alias: true},
	"bytes.TrimPrefix":      {lean: "Std.bytesTrimPrefix", contract: "Bytes.trimPrefix", alias: true},
	"bytes.TrimSuffix":      {lean: "Std.bytesTrimSuffix", contract: "Bytes.trimSuffix", alias: true},
	"bytes.Trim":            {lean: "Std.bytesTrim", contract: "Bytes.trim", alias: true},
	"bytes.TrimLeft":        {lean: "Std.bytesTrimLeft", contract: "Bytes.trimLeft", alias: true},
	"bytes.TrimRight":       {lean: "Std.bytesTrimRight", contract: "Bytes.trimRight", alias: true},
	"bytes.Split":           {lean: "Std.bytesSplit", contract: "Bytes.splitSlice", alias: true},
	"bytes.Fields":          {lean: "Std.bytesFields", contract: "Bytes.fieldsSlice", alias: true},
	"bufio.ScanBytes":       {lean: "Std.bufioScanBytes", alias: true},
	"bufio.ScanLines":       {lean: "Std.bufioScanLines", alias: true},
	"bufio.ScanRunes":       {lean: "Std.bufioScanRunes", alias: true},
	"bufio.ScanWords":       {lean: "Std.bufioScanWords", alias: true},
	"bytes.Cut":             {lean: "Std.bytesCut", alias: true},
	"bytes.SplitAfter":      {lean: "Std.bytesSplitAfter", alias: true},
	"bytes.SplitAfterN":     {lean: "Std.bytesSplitAfterN", alias: true},
	"bytes.Clone":           {lean: "Std.bytesClone"},
	"strings.SplitAfter":    {lean: "Std.stringsSplitAfter"},
	"strings.SplitAfterN":   {lean: "Std.stringsSplitAfterN"},
	"bytes.CutPrefix":       {lean: "Std.bytesCutPrefix", alias: true},
	"bytes.CutSuffix":       {lean: "Std.bytesCutSuffix", alias: true},
	"bytes.SplitN":          {lean: "Std.bytesSplitN", alias: true},
	"bytes.TrimFunc":        {lean: "Std.bytesTrimFunc", alias: true},
	"bytes.TrimLeftFunc":    {lean: "Std.bytesTrimLeftFunc", alias: true},
	"bytes.TrimRightFunc":   {lean: "Std.bytesTrimRightFunc", alias: true},
	"bytes.FieldsFunc":      {lean: "Std.bytesFieldsFunc", alias: true},
	"bytes.Replace":         {lean: "Std.bytesReplace"},
	"bytes.ReplaceAll":      {lean: "Std.bytesReplaceAll"},
	"bytes.ToValidUTF8":     {lean: "Std.bytesToValidUTF8"},
	"bytes.Runes":           {lean: "Std.bytesRunes"},
	"bytes.Map":             {lean: "Std.bytesMap"},
	"bytes.IndexFunc":       {lean: "Std.bytesIndexFunc"},
	"bytes.LastIndexFunc":   {lean: "Std.bytesLastIndexFunc"},
	"bytes.ContainsFunc":    {lean: "Std.bytesContainsFunc"},
	"strings.ContainsFunc":  {lean: "Std.stringsContainsFunc"},
	"bytes.Join":            {lean: "Std.bytesJoin"},
	"bytes.Repeat":          {lean: "Std.bytesRepeat"},
	"bytes.ToLower":         {lean: "Std.bytesToLower", contract: "Bytes.toLower"},
	"bytes.ToUpper":         {lean: "Std.bytesToUpper", contract: "Bytes.toUpper"},
	"bytes.NewBufferString": {lean: "Std.bytesNewBufferString"},
	"bytes.NewBuffer":       {lean: "Std.bytesNewBuffer"},
	"bytes.NewReader":       {lean: "Std.bytesNewReader"},
	"strings.NewReader":     {lean: "Std.stringsNewReader"},
	"math.Abs":              {lean: "Std.mathAbs"},
	"math.Floor":            {lean: "Std.mathFloor"},
	"math.Ceil":             {lean: "Std.mathCeil"},
	"math.Sqrt":             {lean: "Std.mathSqrt"},
	"math.IsNaN":            {lean: "Std.mathIsNaN"},
	"math.IsInf":            {lean: "Std.mathIsInf"},
	"math.Inf":              {lean: "Std.mathInf"},
	"math.NaN":              {lean: "Std.mathNaN"},
	"math.Trunc":            {lean: "Std.mathTrunc"},
	"math.Round":            {lean: "Std.mathRound"},
	"math.Mod":              {lean: "Std.mathMod"},
	"math.Max":              {lean: "Std.mathMax"},
	"math.Min":              {lean: "Std.mathMin"},
	"math.Float64bits":      {lean: "Std.mathFloat64bitsIO"},
	"math.Float64frombits":  {lean: "Std.mathFloat64frombits"},
	"math.Float32bits":      {lean: "Std.mathFloat32bitsIO"},
	"math.Float32frombits":  {lean: "Std.mathFloat32frombits"},
	"math.Pow":              {lean: "Std.mathPow"},
	"math.Exp":              {lean: "Std.mathExp"},
	"math.Log":              {lean: "Std.mathLog"},
	"math.Log2":             {lean: "Std.mathLog2"},
	"math.Sin":              {lean: "Std.mathSin"},
	"math.Cos":              {lean: "Std.mathCos"},
	"math.Cbrt":             {lean: "Std.mathCbrt"},
	"math.Hypot":            {lean: "Std.mathHypot"},
	"math.Log10":            {lean: "Std.mathLog10"},
	"math.Tan":              {lean: "Std.mathTan"},
	"math.Asin":             {lean: "Std.mathAsin"},
	"math.Acos":             {lean: "Std.mathAcos"},
	"math.Atan":             {lean: "Std.mathAtan"},
	"math.Atan2":            {lean: "Std.mathAtan2"},
	"math.Sinh":             {lean: "Std.mathSinh"},
	"math.Cosh":             {lean: "Std.mathCosh"},
	"math.Tanh":             {lean: "Std.mathTanh"},
	"math.Exp2":             {lean: "Std.mathExp2"},
	"math.Expm1":            {lean: "Std.mathExpm1"},
	"math.Log1p":            {lean: "Std.mathLog1p"},
	"math.Signbit":          {lean: "Std.mathSignbitIO"},
	"math.Copysign":         {lean: "Std.mathCopysignIO"},
	"math.Frexp":            {lean: "Std.mathFrexp"},
	"math.Ldexp":            {lean: "Std.mathLdexp"},
	"math.Modf":             {lean: "Std.mathModf"},
	"math.Nextafter":        {lean: "Std.mathNextafter"},
	"math.Dim":              {lean: "Std.mathDim"},
	"math.Remainder":        {lean: "Std.mathRemainder"},
	"math.FMA":              {lean: "Std.mathFMA"},
	"math.Pow10":            {lean: "Std.mathPow10"},
	"math.RoundToEven":      {lean: "Std.mathRoundToEven"},
	"math.Nextafter32":      {lean: "Std.mathNextafter32"},
	"math.Asinh":            {lean: "Std.mathAsinh"},
	"math.Acosh":            {lean: "Std.mathAcosh"},
	"math.Atanh":            {lean: "Std.mathAtanh"},
	"math.Sincos":           {lean: "Std.mathSincos"},
	"math.Lgamma":           {lean: "Std.mathLgamma"},
	"math.Erfinv":           {lean: "Std.mathErfinv"},
	"math.Erfcinv":          {lean: "Std.mathErfcinv"},
	"math.J0":               {lean: "Std.mathJ0"},
	"math.J1":               {lean: "Std.mathJ1"},
	"math.Jn":               {lean: "Std.mathJn"},
	"math.Y0":               {lean: "Std.mathY0"},
	"math.Y1":               {lean: "Std.mathY1"},
	"math.Yn":               {lean: "Std.mathYn"},
	"math.Logb":             {lean: "Std.mathLogb"},
	"math.Ilogb":            {lean: "Std.mathIlogb"},
	"math.Erf":              {lean: "Std.mathErf"},
	"math.Erfc":             {lean: "Std.mathErfc"},
	"math.Gamma":            {lean: "Std.mathGamma"},
	"strconv.FormatFloat":   {lean: "Std.strconvFormatFloat"},
	"strconv.ParseFloat":    {lean: "Std.strconvParseFloat"},
	"path.Clean":            {lean: "Std.pathClean", contract: "Path.clean"},
	"path.Join":             {lean: "Std.pathJoin", variadic: true},
	"path.Split":            {lean: "Std.pathSplit"},
	"path.Base":             {lean: "Std.pathBase", contract: "Path.base"},
	"path.Dir":              {lean: "Std.pathDir", contract: "Path.dir"},
	"path.Ext":              {lean: "Std.pathExt", contract: "Path.ext"},
	"path.IsAbs":            {lean: "Std.pathIsAbs", contract: "Path.isAbs"},
	// The methods of binary.BigEndian and binary.LittleEndian: the receiver
	// has no fields, and the model does not take it. The receiver is
	// argument 0 of inout.
	"encoding/binary.bigEndian.Uint16":          {lean: "Std.binaryBigUint16"},
	"encoding/binary.bigEndian.PutUint16":       {lean: "Std.binaryBigPutUint16", inout: []int{1}},
	"encoding/binary.bigEndian.AppendUint16":    {lean: "Std.binaryBigAppendUint16", appendArg: true},
	"encoding/binary.bigEndian.Uint32":          {lean: "Std.binaryBigUint32"},
	"encoding/binary.bigEndian.PutUint32":       {lean: "Std.binaryBigPutUint32", inout: []int{1}},
	"encoding/binary.bigEndian.AppendUint32":    {lean: "Std.binaryBigAppendUint32", appendArg: true},
	"encoding/binary.bigEndian.Uint64":          {lean: "Std.binaryBigUint64"},
	"encoding/binary.bigEndian.PutUint64":       {lean: "Std.binaryBigPutUint64", inout: []int{1}},
	"encoding/binary.bigEndian.AppendUint64":    {lean: "Std.binaryBigAppendUint64", appendArg: true},
	"encoding/binary.littleEndian.Uint16":       {lean: "Std.binaryLittleUint16"},
	"encoding/binary.littleEndian.PutUint16":    {lean: "Std.binaryLittlePutUint16", inout: []int{1}},
	"encoding/binary.littleEndian.AppendUint16": {lean: "Std.binaryLittleAppendUint16", appendArg: true},
	"encoding/binary.littleEndian.Uint32":       {lean: "Std.binaryLittleUint32"},
	"encoding/binary.littleEndian.PutUint32":    {lean: "Std.binaryLittlePutUint32", inout: []int{1}},
	"encoding/binary.littleEndian.AppendUint32": {lean: "Std.binaryLittleAppendUint32", appendArg: true},
	"encoding/binary.littleEndian.Uint64":       {lean: "Std.binaryLittleUint64"},
	"encoding/binary.littleEndian.PutUint64":    {lean: "Std.binaryLittlePutUint64", inout: []int{1}},
	"encoding/binary.littleEndian.AppendUint64": {lean: "Std.binaryLittleAppendUint64", appendArg: true},
	"encoding/hex.EncodeToString":               {lean: "Std.hexEncodeToString"},
	"encoding/hex.DecodeString":                 {lean: "Std.hexDecodeString"},
	"encoding/hex.EncodedLen":                   {lean: "Std.hexEncodedLen"},
	"encoding/hex.DecodedLen":                   {lean: "Std.hexDecodedLen"},
	"encoding/hex.Encode":                       {lean: "Std.hexEncode", inout: []int{0}, noKeep: true},
	"encoding/hex.Decode":                       {lean: "Std.hexDecode", inout: []int{0}},
	// path/filepath where the separator is / (the platforms of go2lean):
	// the path functions, and ToSlash and FromSlash give the path.
	"path/filepath.Clean":     {lean: "Std.pathClean", contract: "Path.clean"},
	"path/filepath.Join":      {lean: "Std.filepathJoin", variadic: true},
	"path/filepath.Split":     {lean: "Std.pathSplit"},
	"path/filepath.Base":      {lean: "Std.pathBase", contract: "Path.base"},
	"path/filepath.Dir":       {lean: "Std.pathDir", contract: "Path.dir"},
	"path/filepath.Ext":       {lean: "Std.pathExt", contract: "Path.ext"},
	"path/filepath.IsAbs":     {lean: "Std.pathIsAbs", contract: "Path.isAbs"},
	"path/filepath.ToSlash":   {lean: "Std.filepathSlash"},
	"path/filepath.FromSlash": {lean: "Std.filepathSlash"},
}

func (t *translator) stdModel(fn *types.Func) (stdModel, bool) {
	if fn.Pkg() == nil || fn.Pkg() == t.pkg {
		return stdModel{}, false
	}
	if recv := fn.Type().(*types.Signature).Recv(); recv != nil {
		// A method: the key has the name of the type of the receiver.
		rt := recv.Type()
		if p, ok := rt.(*types.Pointer); ok {
			rt = p.Elem()
		}
		if n, ok := types.Unalias(rt).(*types.Named); ok {
			if m, ok := stdModels[fn.Pkg().Path()+"."+n.Obj().Name()+"."+fn.Name()]; ok {
				return m, true
			}
		}
	}
	if m, ok := stdModels[fn.Pkg().Path()+"."+fn.Name()]; ok {
		return m, true
	}
	return libModel(fn)
}

// inoutOf gives the slice and pointer parameters that a function writes.
func (t *translator) inoutOf(fn *types.Func) []int {
	if m, ok := t.stdModel(fn); ok {
		return m.inout
	}
	if t.isDep(fn.Pkg()) {
		return t.depInOut(fn)
	}
	// The method of an instance of a generic type is another object than its
	// declaration (issue #955).
	return t.inout[fn.Origin()]
}

// packedParam gives the index of the ... parameter of callee, counting the
// receiver as 0, if the call passes it separate arguments: then Go puts
// them in a new slice, and no variable of the caller sees what the callee
// writes in it. Else it gives -1.
func packedParam(call *ast.CallExpr, callee *types.Func) int {
	sig := callee.Type().(*types.Signature)
	if !sig.Variadic() || call.Ellipsis.IsValid() {
		return -1
	}
	return len(allParams(sig)) - 1
}

// isDep tells if a package is another package of the program, which
// go2lean translates too: a package of the module (go list gives its
// module), or, with no module, a package that is not of the standard
// library (isStdPath). A package of another module is not: go2lean does not translate
// it (otherModule).
func (t *translator) isDep(p *types.Package) bool {
	if p == nil || p == t.pkg || t.otherModule(p) {
		return false
	}
	if t.opts.modules[p.Path()] != "" {
		return true
	}
	return !isStdPath(p.Path())
}

// names gives the Lean names of the package.
func (t *translator) names() Names {
	if t.opts.Lib {
		return libNames(t.pkg.Name())
	}
	return PackageNames(relPath(t.opts.PkgPath, t.opts.ModulePath), t.pkg.Name())
}

// depNames gives the Lean names of another package of the program: by its
// path from the root of its own module.
func (t *translator) depNames(p *types.Package) Names {
	return PackageNames(relPath(p.Path(), t.opts.modules[p.Path()]), p.Name())
}

// depModule gives the Lean namespace of another package of the program, from
// the root: a parameter or a local with the name of the namespace (`q` of
// package q) would else hide it, and `q.G` would be the method G of the
// value (issue #265).
func (t *translator) depModule(p *types.Package) string {
	return "_root_." + t.depNames(p).Namespace
}

// depInOut gives the in-out parameters of a function of another package.
// It only analyses that package, as findInOut does, and does not translate
// it: a large dependency would take minutes.
func (t *translator) depInOut(fn *types.Func) []int {
	path := fn.Pkg().Path()
	funcs, ok := t.opts.depFuncs[path]
	if !ok {
		funcs = map[string][]int{}
		deep := map[string]map[int]bool{}
		// Set first, so that a cycle that go list would reject cannot loop.
		t.opts.depFuncs[path] = funcs
		t.opts.depDeep[path] = deep
		grow := map[string]*growth{}
		t.opts.depGrow[path] = grow
		res := map[string][]map[int]bool{}
		t.opts.depRes[path] = res
		sums := map[string]*funcSummary{}
		t.opts.depSum[path] = sums
		ins := map[string]bool{}
		t.opts.depInputs[path] = ins
		if srcs, err := t.opts.readPackage(path); err == nil {
			opts := Options{shared: t.opts.shared, exports: t.opts.exports, modules: t.opts.modules, goPackages: t.opts.goPackages, settings: t.opts.settings, depFuncs: t.opts.depFuncs, depDeep: t.opts.depDeep, depGrow: t.opts.depGrow, depRes: t.opts.depRes, depSum: t.opts.depSum, depPairs: t.opts.depPairs, depInputs: t.opts.depInputs, depFacts: t.opts.depFacts}
			if dt, err := check(srcs, opts); err == nil {
				dt.findInOut(dt.funcDecls())
				for fn, idx := range dt.inout {
					funcs[funcKey(fn)] = idx
				}
				dt.findGrowth()
				for fn, g := range dt.growth {
					grow[funcKey(fn)] = g
				}
				dt.findDeepOut()
				for fn, out := range dt.deepOut {
					deep[funcKey(fn)] = out
				}
				dt.findResShares()
				for fn, rs := range dt.resShares {
					res[funcKey(fn)] = rs
				}
				dt.shareSums = dt.newShareSums()
				t.opts.depPairs[path] = dt.shareSums
				dt.findSummaries()
				dt.findParamUses()
				for fn, sum := range dt.sums {
					sum.uses = dt.paramUses[fn]
					sums[funcKey(fn)] = sum
				}
				dt.findInputs(dt.funcDecls(), nil)
				for fn := range dt.inputs {
					ins[funcKey(fn)] = true
				}
				// depPairs keeps dt.
				dt.held, dt.fmtMethodsOf, dt.allUses = nil, nil, nil
			}
		}
	}
	return funcs[funcKey(fn)]
}

// funcDecls gives the functions of the package that the translator can
// translate, in the order of the files.
func (t *translator) funcDecls() []*ast.FuncDecl {
	var funcs []*ast.FuncDecl
	for _, f := range t.files {
		if t.fset.Position(f.Pos()).Filename == builtinsFile {
			continue
		}
		for _, d := range f.Decls {
			d, ok := d.(*ast.FuncDecl)
			if !ok || d.Body == nil || d.Name.Name == "init" || d.Name.Name == "_" {
				continue
			}
			if d.Recv != nil && !t.valueReceiver(d) {
				continue
			}
			funcs = append(funcs, d)
		}
	}
	return funcs
}

func (t *translator) useDep(p *types.Package) {
	if t.deps == nil {
		t.deps = map[string]*types.Package{}
	}
	t.deps[p.Path()] = p
}

// valueReceiver tells if a method has a receiver of a struct type of the
// package, or a pointer to one.
func (t *translator) valueReceiver(d *ast.FuncDecl) bool {
	sig := t.info.Defs[d.Name].Type().(*types.Signature)
	rt := sig.Recv().Type()
	if p, ok := rt.(*types.Pointer); ok {
		rt = p.Elem()
	}
	named, ok := rt.(*types.Named)
	if !ok || named.Obj().Pkg() != t.pkg {
		return false
	}
	if _, ok = named.Underlying().(*types.Struct); ok {
		return true
	}
	return plainNamed(named)
}

// plainNamed tells if a type is a named type that is not a struct and not
// an interface, and that go2lean translates: a type with no type parameters
// whose underlying type is a basic type, a slice, an array or a map (`type ID
// string`, `type Kind int`, `type IDs []string`, `type M map[string]int`). In
// Lean it is an abbreviation of the type that it names.
func plainNamed(ty types.Type) bool {
	named, ok := ty.(*types.Named)
	if !ok || named.TypeParams().Len() > 0 || named.TypeArgs().Len() > 0 {
		return false
	}
	switch u := named.Underlying().(type) {
	case *types.Basic:
		return u.Info()&types.IsUntyped == 0
	case *types.Slice, *types.Array, *types.Map, *types.Signature:
		return true
	}
	return false
}

// funcObj gives the types.Func of a function declaration.
func (t *translator) funcObj(fd *ast.FuncDecl) *types.Func {
	return t.info.Defs[fd.Name].(*types.Func)
}

// unnamedRecv tells if fn is a method of a type that has no name, such as
// the method Error of the interface of the universe type error, or a method
// that an interface literal embeds. The translator has no Lean name for it.
func unnamedRecv(fn *types.Func) bool {
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() == nil {
		return false
	}
	rt := sig.Recv().Type()
	if p, ok := rt.(*types.Pointer); ok {
		rt = p.Elem()
	}
	_, named := rt.(*types.Named)
	return !named
}

// methodName gives the Lean name of a method. The type `ID` of `type ID
// string` is an abbreviation, so Lean reads `x.get` for `x : IDs` as the
// method `IDs.get` before `Slice.get`; the translation uses these names of
// the library for the values of the type. So the name of a method of such a
// type that starts with a lower case letter has a prime.
//
// A method with the name of a type of its package (`func (l *List) Iter()
// Iter`) has a prime too. In the body of `def List.Iter`, Lean reads `Iter`
// as the function itself, and in the other methods of `List` as `List.Iter`,
// not as the type.
//
// A method with a name that Lean or go2lean makes in the namespace of the
// type (madeName: `isNil` of an interface, `chainLength`, `mk`) has a prime
// too: else Lean has two definitions of one name (issue #107).
func (t *translator) methodName(named *types.Named, name string) string {
	if plainNamed(named) && name != "" && name[0] >= 'a' && name[0] <= 'z' {
		return leanName(name + "'")
	}
	if madeName(named.Origin(), name) {
		return leanName(name + "'")
	}
	if p := named.Obj().Pkg(); p != nil {
		if _, ok := p.Scope().Lookup(name).(*types.TypeName); ok {
			return leanName(name + "'")
		}
	}
	return leanName(name)
}

// funcLeanName gives a name outside a direct call. Only a direct call
// can provide the view needed by an imported heap function.
func (t *translator) funcLeanName(fn *types.Func) string {
	if t.depHeap(fn) != nil {
		at := t.cur
		if at == nil {
			at = t.files[0]
		}
		return t.unsupportedIn(at, "a cross-package heap function used outside a direct call", issuePackageHeap)
	}
	return t.callableLeanName(fn)
}

// callableLeanName gives the Lean name of a function or method: F or T.M.
func (t *translator) callableLeanName(fn *types.Func) string {
	sig := fn.Type().(*types.Signature)
	if m, ok := t.stdModel(fn); ok {
		if m.lib != "" {
			t.useLib(m.lib)
		}
		return m.lean
	}
	if t.isDep(fn.Pkg()) {
		if t.depLeftOut(nil, fn) {
			return "sorry"
		}
		t.useDep(fn.Pkg())
		prefix := t.depModule(fn.Pkg()) + "."
		if sig.Recv() != nil {
			rt := sig.Recv().Type()
			if p, ok := rt.(*types.Pointer); ok {
				rt = p.Elem()
			}
			return prefix + leanName(rt.(*types.Named).Obj().Name()) + "." + t.methodName(rt.(*types.Named), fn.Name())
		}
		return prefix + leanName(fn.Name())
	}
	if sig.Recv() != nil {
		rt := sig.Recv().Type()
		if p, ok := rt.(*types.Pointer); ok {
			rt = p.Elem()
		}
		named := rt.(*types.Named)
		return leanName(named.Obj().Name()) + "." + t.methodName(named, fn.Name())
	}
	return t.qualified(fn.Name())
}

// qualified gives the Lean name of a function, a type or a variable of the
// package. In `def T.m` and in `structure T`, Lean opens the namespace T, so
// it reads `f` as the field or the method `T.f` of T (in `def T.f`, as the
// function itself), not as the name of the package. Then the name is the
// full name, from the root: a parameter or a local with the name of the
// namespace would else hide it (issue #265).
func (t *translator) qualified(name string) string {
	if t.ns != nil && t.hasMember(t.ns, name) {
		return "_root_." + t.names().Namespace + "." + leanName(name)
	}
	return leanName(name)
}

// hasMember tells if a type of the package has a member in Lean with the
// name: a field or a method of a struct, a case or a method of the sum
// type of an interface, or a name that Lean or go2lean makes for the type
// (madeName).
func (t *translator) hasMember(named *types.Named, name string) bool {
	named = named.Origin()
	if madeName(named, name) {
		return true
	}
	for i := 0; i < named.NumMethods(); i++ {
		if named.Method(i).Name() == name {
			return true
		}
	}
	switch u := named.Underlying().(type) {
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if u.Field(i).Name() == name {
				return true
			}
		}
	case *types.Interface:
		for i := 0; i < u.NumMethods(); i++ {
			if u.Method(i).Name() == name {
				return true
			}
		}
		for _, im := range t.implsOf(named.Obj()) {
			if im.Name() == name {
				return true
			}
		}
	}
	return false
}

// leanMadeNames are the names that Lean makes in the namespace of a
// structure (a struct) or of an inductive type (the sum type of an
// interface), as Lean 4.36 makes them. The names with a number
// (`rec_1`, `below_1`, `brecOn_1`, `_sizeOf_1`) are in madeName.
var leanMadeNames = map[string]bool{
	"mk": true, "rec": true, "recOn": true, "casesOn": true, "noConfusion": true, "noConfusionType": true,
	"ctorIdx": true, "ctorElim": true, "ctorElimType": true, "below": true, "brecOn": true, "sizeOf": true,
}

// madeName tells if Lean or go2lean makes a definition with the name in the
// namespace of the type (issue #107), besides its fields and methods:
//
//   - for a struct and for an interface, the names that Lean makes for a
//     structure and an inductive type (leanMadeNames);
//   - for an interface, the case nil and the function isNil of its sum type
//     (interfaceDecl);
//   - for a struct with one field that points to itself, chainLength,
//     chainLength_none and chainLength_some (structDecl);
//   - for a struct that is an error, errType_name, errType_error and
//     errType_unwrap (errTypeInstance).
//
// It does not depend on the package that translates the type, so a call
// of a method of another package of the program has the same name.
func madeName(named *types.Named, name string) bool {
	switch u := named.Underlying().(type) {
	case *types.Interface:
		return leanMadeNames[name] || leanNumbered(name) || name == "nil" || name == "isNil"
	case *types.Struct:
		if leanMadeNames[name] || leanNumbered(name) {
			return true
		}
		switch name {
		case "chainLength", "chainLength_none", "chainLength_some":
			self := 0
			for i := 0; i < u.NumFields(); i++ {
				if p, ok := u.Field(i).Type().(*types.Pointer); ok && types.Identical(p.Elem(), named) {
					self++
				}
			}
			return self == 1
		case "errType_name", "errType_error", "errType_unwrap":
			errI := types.Universe.Lookup("error").Type().Underlying().(*types.Interface)
			return named.TypeParams().Len() == 0 && (types.Implements(named, errI) || types.Implements(types.NewPointer(named), errI))
		}
	}
	return false
}

// leanNumbered tells if Lean can make the name for a nested or a recursive
// type: rec_1, below_1, brecOn_1, and _sizeOf_1 and the others.
func leanNumbered(name string) bool {
	if strings.HasPrefix(name, "_sizeOf_") {
		return true
	}
	for _, p := range []string{"rec_", "below_", "brecOn_"} {
		if n, ok := strings.CutPrefix(name, p); ok && n != "" && strings.Trim(n, "0123456789") == "" {
			return true
		}
	}
	return false
}

// allParams gives the parameters of a function, with the receiver first.
func allParams(sig *types.Signature) []*types.Var {
	var ps []*types.Var
	if sig.Recv() != nil {
		ps = append(ps, sig.Recv())
	}
	for i := 0; i < sig.Params().Len(); i++ {
		ps = append(ps, sig.Params().At(i))
	}
	return ps
}

// findInOut finds the slice parameters that each function writes: with
// a[i] = v, a swap, or by passing a to a function that writes that parameter.
// In Go the caller sees these writes, because a slice shares its memory. In
// the model a slice is a value, so the function returns the final value and
// the caller assigns it back. This is the same as Go if no other slice shares
// the memory, which the translator checks (see checkAliasing).
func (t *translator) findInOut(funcs []*ast.FuncDecl) {
	t.inout = map[*types.Func][]int{}
	t.paramUses, t.allUses = nil, nil
	if t.hasTrusted() {
		t.findParamUses()
	}
	for changed := true; changed; {
		changed = false
		for _, fd := range funcs {
			fn := t.funcObj(fd)
			params := allParams(fn.Type().(*types.Signature))
			written := map[types.Object]bool{}
			if docHas(fd.Doc, "//lean:trusted") {
				// No rule rejects the writes that this function misses.
				for i, use := range t.paramUses[fn] {
					written[params[i]] = use&usedWrite != 0
				}
			}
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.AssignStmt:
					for _, l := range n.Lhs {
						if id := t.sharedRoot(l); id != nil {
							written[t.info.Uses[id]] = true
						}
					}
				case *ast.IncDecStmt:
					if id := t.sharedRoot(n.X); id != nil {
						written[t.info.Uses[id]] = true
					}
				case *ast.CallExpr:
					if isBuiltinCall(t.info, n, "copy") || isBuiltinCall(t.info, n, "delete") || isBuiltinCall(t.info, n, "clear") {
						// copy(dst, src) writes dst: the variable, a part of it
						// (dst[i:]) or a field. So does delete(s.m, k) with s.m.
						if id, _ := t.placeRoot(n.Args[0]); id != nil {
							written[t.info.Uses[id]] = true
						}
					}
					if place, _ := t.acquireHavoc(n); place != nil {
						// s.mu.Lock() and s.ready.Load() make *s unknown: they
						// write s (issues #147, #152).
						if id, _ := t.placeRoot(place); id != nil {
							written[t.info.Uses[id]] = true
						}
						if t.stateWrite(n) == nil {
							return true
						}
					}
					if op := t.stateWrite(n); op != nil {
						// b.WriteString(s) writes the buffer: through a pointer, or in a
						// field behind a pointer.
						if id := t.sharedRoot(op.recv); id != nil {
							written[t.info.Uses[id]] = true
						} else if id, ok := ast.Unparen(op.recv).(*ast.Ident); ok && (op.ptr || op.typ == "UrlValues") {
							written[t.info.Uses[id]] = true
						}
						// r.Read(p) and b.Read(p) write the memory of p: p, a part
						// of it (p[i:]) or a field (s.buf) is written (issue #141).
						for _, a := range op.slices() {
							if id, _ := t.placeRoot(a); id != nil {
								written[t.info.Uses[id]] = true
							}
						}
						return true
					}
					callee := t.calledFunc(n)
					if callee == nil {
						return true
					}
					args := n.Args
					if sel, ok := ast.Unparen(n.Fun).(*ast.SelectorExpr); ok && callee.Type().(*types.Signature).Recv() != nil {
						args = append([]ast.Expr{sel.X}, args...)
					}
					for _, i := range t.inoutOf(callee) {
						if i < len(args) && i != packedParam(n, callee) {
							// A variable, or the root of a place (issue #85):
							// p.items, a[:k], &x.f.
							if id, _ := t.placeRoot(t.inoutArg(args[i])); id != nil {
								written[t.info.Uses[id]] = true
							}
						}
					}
				}
				return true
			})
			var idx []int
			for i, p := range params {
				if isHeapPtr(p.Type()) {
					continue // an address: the heap has the writes (issue #90)
				}
				switch p.Type().Underlying().(type) {
				case *types.Slice, *types.Pointer, *types.Map:
					if written[p] {
						idx = append(idx, i)
					}
				}
			}
			if len(idx) != len(t.inout[fn]) {
				t.inout[fn] = idx
				changed = true
			}
		}
	}
}

// typeOf gives the type of an expression, or nil if go/types records none:
// it records no type for a package name, as in pkg.Var, or for the v.(type)
// of a type switch. In an instance of a generic function with union
// constraints (mono.go), a type parameter is its type in the instance.
func (t *translator) typeOf(e ast.Expr) types.Type {
	if ty := t.info.Types[e].Type; ty != nil {
		return t.substType(ty)
	}
	return nil
}

// isPointer tells if an expression has a pointer type. A pointer to a
// type marked //lean:heap is not: it is an address, a plain value (issue
// #90).
func (t *translator) isPointer(e ast.Expr) bool {
	if typ := t.typeOf(e); typ != nil {
		if isHeapPtr(typ) {
			return false
		}
		_, ok := typ.Underlying().(*types.Pointer)
		return ok
	}
	return false
}

// isSliceOrMap tells if an expression has a slice or map type.
func (t *translator) isSliceOrMap(e ast.Expr) bool {
	if typ := t.typeOf(e); typ != nil {
		switch typ.Underlying().(type) {
		case *types.Slice, *types.Map:
			return true
		}
	}
	return false
}

// sharedRoot gives the root variable of an assignment target, if the
// target is memory that the root shares with other code: an element of a
// slice, or a value that a pointer points to. Else it gives nil: an
// assignment to a variable or to a field of a struct value is local.
func (t *translator) sharedRoot(l ast.Expr) *ast.Ident {
	shared := false
	e := l
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			if shared {
				return x
			}
			return nil
		case *ast.SelectorExpr:
			if t.isHeapPtrExpr(x.X) {
				return nil // a write of the heap (issue #90), not of the root
			}
			if t.isPointer(x.X) {
				shared = true
			}
			e = x.X
		case *ast.IndexExpr:
			if t.isSliceOrMap(x.X) {
				shared = true
			}
			e = x.X
		case *ast.SliceExpr:
			// a[i:j][k] = v (an alias, issue #86) writes a.
			e = x.X
		case *ast.StarExpr:
			if t.isHeapPtrExpr(x.X) {
				return nil
			}
			shared = true
			e = x.X
		default:
			return nil
		}
	}
}

func identOf(e ast.Expr) *ast.Ident {
	switch x := e.(type) {
	case *ast.Ident:
		return x
	case *ast.SelectorExpr:
		return x.Sel
	}
	return nil
}

// throughPointer tells if an assignment target is behind a pointer.
func (t *translator) throughPointer(l ast.Expr) bool {
	e := l
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SelectorExpr:
			if t.isPointer(x.X) {
				return true
			}
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.StarExpr:
			return true
		default:
			return false
		}
	}
}

// calledFunc gives the function or method of the package that a call calls,
// or nil.
func (t *translator) calledFunc(c *ast.CallExpr) *types.Func {
	fun := ast.Unparen(c.Fun)
	// F[int](x): an explicit instantiation.
	switch ix := fun.(type) {
	case *ast.IndexExpr:
		if _, ok := t.info.Instances[identOf(ix.X)]; ok {
			fun = ix.X
		}
	case *ast.IndexListExpr:
		fun = ix.X
	}
	switch fn := fun.(type) {
	case *ast.Ident:
		if f, ok := t.info.Uses[fn].(*types.Func); ok && f.Pkg() == t.pkg {
			return f
		}
	case *ast.SelectorExpr:
		if sel, ok := t.info.Selections[fn]; ok && sel.Kind() == types.MethodVal {
			if f, ok := sel.Obj().(*types.Func); ok && f.Pkg() == t.pkg {
				return f
			}
		}
		// pkg.F of a standard library package with a model, or of another
		// package of the program.
		if f, ok := t.info.Uses[fn.Sel].(*types.Func); ok {
			if _, ok := t.stdModel(f); ok {
				return f
			}
			if t.isDep(f.Pkg()) {
				return f
			}
		}
		if sel, ok := t.info.Selections[fn]; ok && sel.Kind() == types.MethodVal {
			if f, ok := sel.Obj().(*types.Func); ok && t.isDep(f.Pkg()) {
				return f
			}
		}
	}
	return nil
}

// errorf records an error at the position of n and returns a placeholder,
// so that the translation can continue and find more errors.
func (t *translator) errorf(pos token.Pos, format string, args ...any) string {
	return t.record(&Error{Pos: t.fset.Position(pos), Msg: fmt.Sprintf(format, args...)})
}

// record records an error and returns a placeholder, as errorf does.
func (t *translator) record(e *Error) string {
	t.errs = append(t.errs, e)
	return "sorry"
}

func (t *translator) run() (*Result, error) {
	names := t.names()
	ns := names.Namespace
	t.findSortTypes()
	t.scope = t.newScope()
	t.checkImportedFlagInits()
	for _, file := range t.files {
		for _, d := range file.Decls {
			if g, ok := d.(*ast.GenDecl); ok && g.Tok == token.VAR {
				t.checkFmtHooks(g)
			} else {
				t.checkDeclTypeArgs(d)
			}
		}
	}
	t.checkNetValues()
	t.checkCsv()
	t.checkJson()
	t.checkStdBuild()
	t.checkFlagMut()
	t.checkUrlValues()

	var structs, ifaces []*ast.TypeSpec
	var funcs []*ast.FuncDecl
	var varDecls []*ast.GenDecl
	var inits []*ast.FuncDecl
	t.funcNames = map[string]bool{}
	for _, f := range t.files {
		if t.fset.Position(f.Pos()).Filename == builtinsFile {
			continue
		}
		for _, d := range f.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				if d.Recv != nil {
					if !t.valueReceiver(d) {
						t.report(t.info.Defs[d.Name], d, "methods on types that are not structs")
						continue
					}
				}
				if d.Body == nil {
					t.report(t.info.Defs[d.Name], d, "functions without a body")
					continue
				}

				if d.Name.Name == "init" {
					inits = append(inits, d)
					continue
				}
				if d.Name.Name == "_" {
					t.report(t.info.Defs[d.Name], d, "functions named _")
					continue
				}
				if t.collectDef(d) {
					continue // a definition for contracts (defs.go)
				}
				funcs = append(funcs, d)
				if d.Recv == nil {
					t.funcNames[d.Name.Name] = true
				}
			case *ast.GenDecl:
				switch d.Tok {
				case token.IMPORT, token.CONST:
					// Constants are folded where they are used.
				case token.VAR:
					varDecls = append(varDecls, d)
				case token.TYPE:
					for _, s := range d.Specs {
						ts := s.(*ast.TypeSpec)
						if _, ok := ts.Type.(*ast.InterfaceType); ok && !ts.Assign.IsValid() && ts.TypeParams == nil {
							ifaces = append(ifaces, ts)
							continue
						}
						if !ts.Assign.IsValid() && plainNamed(t.info.Defs[ts.Name].Type()) {
							structs = append(structs, ts)
							continue
						}
						if _, ok := ts.Type.(*ast.StructType); !ok || ts.Assign.IsValid() {
							t.report(t.info.Defs[ts.Name], ts, "type declarations other than structs and the named types of basic types, slices, arrays, maps and functions")
							continue
						}
						structs = append(structs, ts)
					}
				}
			}
		}
	}

	// The functions of concurrent programs are translated to state machines.
	sysEntries, sysMembers := t.systemFuncs(funcs)
	structs = t.seqStructs(structs, t.files, sysMembers)
	var seq []*ast.FuncDecl
	for _, fd := range funcs {
		if !sysMembers[fd] {
			seq = append(seq, fd)
		}
	}
	allFuncs := funcs
	funcs = t.order(seq)
	t.findInOut(funcs)
	t.findHandOut(funcs)
	for _, g := range varDecls {
		t.checkHandOut(g)
	}
	t.findAppendRet(funcs)
	t.findInputs(funcs, nil)
	t.findStateVars(varDecls, allFuncs)
	t.checkOmittedStorage(varDecls, allFuncs, funcs, inits)
	t.findHeap(funcs)
	t.findHeapEffects(funcs)
	t.checkHeapSystem(allFuncs, sysMembers)
	t.checkStateSync(funcs)
	vars := t.pkgVars(varDecls, allFuncs, inits)
	t.dropFailedUnreachable()
	t.findPackageViews(funcs)

	var b strings.Builder
	b.WriteString(GenHeader)
	fmt.Fprintf(&b, "-- The model of package %s. `go2lean gen` overwrites this file.\n", t.pkg.Name())
	// The regexp model uses the Unicode tables for replacement names.
	// Import only the prerequisites here to avoid a cycle through Go2Lean.
	if t.opts.Lib && t.pkg.Name() == "unicode" {
		b.WriteString("import Go2Lean.Unsigned\nimport Go2Lean.Sub\nimport Go2Lean.Tactic\n")
	} else {
		b.WriteString("import Go2Lean\n")
	}
	b.WriteString("@@DEPS@@\nopen Go2Lean Std.WP\n\n")
	b.WriteString("set_option linter.unusedVariables false\n\n")
	fmt.Fprintf(&b, "namespace %s\n", ns)

	res := &Result{Names: names, Package: t.pkg}
	var namedOK []*types.TypeName
	for _, s := range t.orderStructs(structs) {
		obj := t.info.Defs[s.Name].(*types.TypeName)
		var text string
		if _, isStruct := obj.Type().Underlying().(*types.Struct); !isStruct {
			if t.scope.dropped[obj] || !t.attempt(obj, s, func() {
				if heapNamed(obj.Type()) != nil {
					t.heapNeeds(s, "//lean:heap on a type that is not a struct")
				}
				text = t.namedDecl(s)
			}) {
				continue
			}
			b.WriteString("\n")
			b.WriteString(text)
			namedOK = append(namedOK, obj)
			continue
		}
		if t.scope.dropped[obj] || !t.attempt(obj, s, func() {
			if heapNamed(obj.Type()) != nil {
				t.checkHeapType(s)
			}
			text = t.structDecl(s)
		}) {
			continue
		}
		b.WriteString("\n")
		b.WriteString(text)
		res.Structs = append(res.Structs, obj)
	}
	t.heapStores = heapTypes(res.Structs)

	t.anyStructs, t.anyNamed = res.Structs, namedOK
	b.WriteString("@@ANY@@")
	for _, is := range ifaces {
		obj := t.info.Defs[is.Name]
		var text string
		if t.scope.dropped[obj] || !t.attempt(obj, is, func() { text = t.interfaceDecl(is) }) {
			continue
		}
		b.WriteString("\n")
		b.WriteString(text)
	}

	for _, vs := range vars {
		obj := t.objOf(vs)
		var text string
		if t.scope.dropped[obj] || !t.attempt(obj, vs, func() { text = t.pkgVarDecl(vs) }) {
			continue
		}
		b.WriteString("\n")
		b.WriteString(text)
	}
	// The init functions run after the variables have their values.
	b.WriteString(t.initSection(inits))
	// The state of the package (issue #90, #134): the stores of the marked
	// types, and the variables that change, with their values after the
	// init functions. Then the definitions for contracts, which read it.
	if t.hasState() {
		b.WriteString(t.memDecl(t.heapStores, t.stateFields()))
	}
	t.checkPackageStartup()
	b.WriteString(t.leanDefsText())

	t.dispatched = map[string]bool{}
	// The ErrType instance of an error type comes after its methods.
	pendingErr := t.errMethods()
	for tn := range pendingErr {
		if t.scope.dropped[tn] {
			delete(pendingErr, tn)
		}
	}
	written := func(fobj *types.Func) {
		for _, tn := range sortedTypeNames(pendingErr) {
			ms := pendingErr[tn]
			for i, m := range ms {
				if m == fobj {
					ms = append(ms[:i:i], ms[i+1:]...)
					break
				}
			}
			pendingErr[tn] = ms
			if len(ms) == 0 {
				b.WriteString(t.errTypeInstance(tn))
				delete(pendingErr, tn)
			}
		}
	}
	for _, fd := range funcs {
		fobj := t.funcObj(fd)
		if c := t.rec[fobj]; c != nil {
			// The functions that call each other are one definition.
			if fd == c.funcs[0] {
				text, made := t.cycleDecls(c)
				b.WriteString(text)
				res.Funcs = append(res.Funcs, made...)
				for _, fn := range made {
					written(fn.Obj)
				}
			}
			continue
		}
		if t.scope.dropped[fobj] {
			continue
		}
		var text strings.Builder
		var made []Func
		// A function that nothing reachable uses is left out if it does not
		// translate, and so are the dispatchers that it asked for.
		dispatched := maps.Clone(t.dispatched)
		if !t.attempt(fobj, fd, func() {
			// The dispatchers of the interface methods that fd calls come first.
			text.WriteString(t.dispatchers(fd))
			insts := t.monoInstances(fobj)
			if insts == nil {
				insts = []monoInst{{}}
			}
			for _, in := range insts {
				t.typeSubst, t.monoSuffix = in.subst, in.suffix
				fn := t.funcDecl(fd)
				t.typeSubst, t.monoSuffix = nil, ""
				text.WriteString("\n")
				text.WriteString(fn.text)
				made = append(made, t.madeFunc(fd, fn))
			}
		}) {
			t.dispatched = dispatched
			continue
		}
		b.WriteString(text.String())
		res.Funcs = append(res.Funcs, made...)
		written(fobj)
	}
	for _, e := range sysEntries {
		b.WriteString("\n")
		b.WriteString(t.systemDecl(e, allFuncs))
		res.Systems = append(res.Systems, leanName(e.Name.Name))
		for _, d := range t.directives(e.Doc) {
			if d.kind == "terminates" {
				res.Terminating = append(res.Terminating, leanName(e.Name.Name))
			}
		}
	}
	res.Always, res.SystemRuns = t.always, t.sysRuns
	for i := range res.SystemRuns {
		res.SystemRuns[i].Strings = t.sysStrings
	}
	fmt.Fprintf(&b, "\nend %s\n", ns)

	t.checkUnusedDirectives()
	t.genText = b.String()

	if len(t.errs) > 0 {
		sort.SliceStable(t.errs, func(i, j int) bool {
			a, b := t.errs[i].Pos, t.errs[j].Pos
			if a.Filename != b.Filename {
				return a.Filename < b.Filename
			}
			if a.Line != b.Line {
				return a.Line < b.Line
			}
			return a.Column < b.Column
		})
		errs := make([]error, len(t.errs))
		for i, e := range t.errs {
			errs[i] = e
		}
		return nil, errors.Join(errs...)
	}
	var deps []Dep
	for path, p := range t.deps {
		deps = append(deps, Dep{Path: path, Names: t.depNames(p)})
	}
	sort.Slice(deps, func(i, j int) bool { return deps[i].GenModule < deps[j].GenModule })
	imports := ""
	for _, d := range deps {
		imports += "import " + d.GenModule + "\n"
	}
	var libs []string
	for l := range t.libs {
		libs = append(libs, l)
	}
	sort.Strings(libs)
	for _, l := range libs {
		// The proofs register the contracts for the proofs of the callers.
		imports += "import " + LibRoot + ".Proofs." + l + "\n"
	}
	res.Deps = deps
	res.State = len(t.stateFields()) > 0 || len(t.packageViews) > 0
	res.MemName = t.memName()
	res.kept, res.why = t.keptNames(res, namedOK), t.whyNames()
	res.capTaint = t.capTaintNames()
	res.sortTaint = t.sortTaintNames()
	res.recTaint = t.recTaintNames()
	res.Gen = strings.Replace(b.String(), "@@DEPS@@\n", imports, 1)
	res.Gen = strings.Replace(res.Gen, "@@ANY@@", t.anyDecl(res.Structs, namedOK), 1)
	if !t.opts.Lib {
		// The proof is about the Unicode tables of the target Go (#469).
		res.Unicode = UnicodeUses(res.Gen)
		if note := AssumptionNote(res.Unicode); note != "" {
			const mark = "`go2lean gen` overwrites this file.\n"
			res.Gen = strings.Replace(res.Gen, mark, mark+"-- Unicode: this model "+note+".\n", 1)
		}
	}
	if t.usesAny {
		res.Any = t.anyCases(res.Structs, namedOK)
	}
	res.ExportedVars = t.exportedConstVars(res.Gen)
	return res, nil
}

// madeFunc gives the translated function fn of fd for the result.
func (t *translator) madeFunc(fd *ast.FuncDecl, fn funcOut) Func {
	fobj := t.funcObj(fd)
	hasLoop := false
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n.(type) {
		case *ast.ForStmt, *ast.RangeStmt:
			hasLoop = true
		}
		return !hasLoop
	})
	t.recTainted()
	outer := ""
	if l := t.lifted[fobj.Name()]; l != nil && fd.Recv == nil {
		outer = l.outer
	}
	return Func{TypeBinders: fn.tbinders, TypeParams: fn.tparams, Lifted: outer, Recurses: t.recTaint[fobj], Name: fn.name, Params: fn.params, Obj: fobj,
		InOut: t.inout[fobj], HasLoop: hasLoop, Trusted: fn.trusted, Input: t.inputs[fobj], Heap: t.heapFuncs[fobj],
		Pre: fn.pre, Post: fn.post, MayPanic: fn.mayPanic, HeapContract: fn.heapContract, Defs: fn.defs, Binders: fn.binders, ResultType: fn.resultType}
}

// order sorts the functions so that each function comes after the functions
// that it calls, because Lean requires a definition before its use. The
// functions that call each other are together (recursion.go).
func (t *translator) order(funcs []*ast.FuncDecl) []*ast.FuncDecl {
	edges := t.findCycles(funcs)
	done := map[*ast.FuncDecl]bool{}
	var out []*ast.FuncDecl
	var visit func(fd *ast.FuncDecl)
	visit = func(fd *ast.FuncDecl) {
		if done[fd] {
			return
		}
		// The functions of a cycle come together, after what they use.
		group := []*ast.FuncDecl{fd}
		if c := t.rec[t.funcObj(fd)]; c != nil {
			group = c.funcs
		}
		for _, g := range group {
			done[g] = true
		}
		for _, g := range group {
			for _, e := range edges[g] {
				visit(e.to)
			}
		}
		out = append(out, group...)
	}
	// The Error and Unwrap methods of the error types come first, because
	// the ErrType instance of a type comes after them, and a function that
	// uses a value of the type as an error needs the instance.
	for _, fd := range funcs {
		if fd.Recv != nil && (fd.Name.Name == "Error" || fd.Name.Name == "Unwrap") {
			if sig := t.funcObj(fd).Type().(*types.Signature); sig.Recv() != nil {
				rt := sig.Recv().Type()
				if p, ok := rt.(*types.Pointer); ok {
					rt = p.Elem()
				}
				if t.errTypeOf(rt) != nil {
					visit(fd)
				}
			}
		}
	}
	for _, fd := range funcs {
		visit(fd)
	}
	return out
}

// orderStructs sorts the struct types so that each type comes after the
// types of its fields.
func (t *translator) orderStructs(structs []*ast.TypeSpec) []*ast.TypeSpec {
	byObj := map[types.Object]*ast.TypeSpec{}
	for _, s := range structs {
		byObj[t.info.Defs[s.Name]] = s
	}
	seen := map[*ast.TypeSpec]bool{}
	var out []*ast.TypeSpec
	var visit func(s *ast.TypeSpec)
	visit = func(s *ast.TypeSpec) {
		if seen[s] {
			return
		}
		seen[s] = true
		ast.Inspect(s.Type, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				if dep, ok := byObj[t.info.Uses[id]]; ok {
					visit(dep)
				}
			}
			return true
		})
		out = append(out, s)
	}
	for _, s := range structs {
		visit(s)
	}
	return out
}

// namedDecl translates `type ID string`, `type IDs []string` and the other
// named types that are not structs: a Lean abbreviation, so that the type has
// the operations and instances of its underlying type, and a method is a
// function `ID.M`.
func (t *translator) namedDecl(s *ast.TypeSpec) string {
	t.noAny = true
	defer func() { t.noAny = false }()
	obj := t.info.Defs[s.Name].(*types.TypeName)
	u := obj.Type().Underlying()
	return fmt.Sprintf("/-- `type %s %s` -/\nabbrev %s := %s\n", s.Name.Name, types.TypeString(u, t.qualifier), leanName(s.Name.Name), t.leanType(u, s))
}

func (t *translator) structDecl(s *ast.TypeSpec) string {
	t.noAny = true
	obj := t.info.Defs[s.Name].(*types.TypeName)
	st := obj.Type().Underlying().(*types.Struct)
	t.ns, _ = obj.Type().(*types.Named)
	defer func() { t.noAny, t.ns = false, nil }()
	var b strings.Builder
	if heapNamed(obj.Type()) != nil {
		fmt.Fprintf(&b, "/-- `type %s struct` (`//lean:heap`: its values are in the heap) -/\n", s.Name.Name)
	} else {
		fmt.Fprintf(&b, "/-- `type %s struct` -/\n", s.Name.Name)
	}
	tparams := ""
	if named, ok := obj.Type().(*types.Named); ok && named.TypeParams().Len() > 0 {
		var names []string
		var insts []string
		for i := 0; i < named.TypeParams().Len(); i++ {
			tp := named.TypeParams().At(i)
			names = append(names, leanName(tp.Obj().Name()))
			insts = append(insts, t.constraintInstances(tp, s)...)
		}
		tparams = " (" + strings.Join(names, " ") + " : Type) " + strings.Join(insts, " ")
	}
	fmt.Fprintf(&b, "structure %s%s where\n", leanName(s.Name.Name), tparams)
	for i := 0; i < st.NumFields(); i++ {
		f := st.Field(i)
		if f.Embedded() {
			t.unsupportedFix(s, "embedded fields",
				fmt.Sprintf("embedded field %s of type %s in struct %s", f.Name(), types.TypeString(f.Type(), t.qualifier), s.Name.Name),
				embeddedFix(f, s.Name.Name, t.qualifier))
			continue
		}
		if f.Name() == "_" {
			// A blank field takes part in a positional literal and a copy,
			// but not in ==, and no code can read it (issue #341).
			t.unsupported(s, "a blank field (_ "+types.TypeString(f.Type(), t.qualifier)+") in struct "+s.Name.Name+": Go does not compare it with ==, and a positional literal sets it, so the model has no faithful field for it (name the field, or remove it)")
			continue
		}
		ty := t.leanType(f.Type(), s)
		fmt.Fprintf(&b, "  %s : %s := %s\n", leanField(f.Name()), ty, t.zero(f.Type(), s))
	}
	// Lean derives Inhabited from the `default` of the field types, which is
	// not the zero value of a field of a fixed array type (issue #388). Such
	// a structure has the instance {}: its field defaults, which are the
	// zero values.
	zeroInst := false
	for i := 0; i < st.NumFields(); i++ {
		if !st.Field(i).Embedded() && !t.defaultIsZero(st.Field(i).Type()) {
			zeroInst = true
		}
	}
	// Lean cannot derive DecidableEq for a structure that contains itself,
	// or for one that contains such a structure.
	selfPtr := []string{}
	for i := 0; i < st.NumFields() && heapNamed(obj.Type()) == nil; i++ {
		if p, ok := st.Field(i).Type().(*types.Pointer); ok && types.Identical(p.Elem(), obj.Type()) {
			selfPtr = append(selfPtr, st.Field(i).Name())
		}
	}
	var derives []string
	if named, ok := obj.Type().(*types.Named); ok && named.TypeParams().Len() > 0 {
		// A generic structure: Lean derives Inhabited from the instances of
		// its parameters.
	} else if containsFunc(obj.Type(), map[types.Type]bool{}) {
		// A Lean function has no Repr and no DecidableEq, and Go cannot
		// compare such a struct either.
	} else if len(selfPtr) > 0 || containsRecursive(obj.Type(), map[types.Type]bool{}) || containsMap(obj.Type(), map[types.Type]bool{}) ||
		containsError(obj.Type(), map[types.Type]bool{}) || containsFloat(obj.Type(), map[types.Type]bool{}) ||
		containsBigInt(obj.Type(), map[types.Type]bool{}) {
		// GoMap has no DecidableEq, and Go cannot compare such a struct
		// either. Err has none: two errors of errors.New with the same text
		// are not equal in Go. BigInt has none: the pointers of two big.Int
		// with the same value are not equal in Go.
		derives = append(derives, "Repr")
	} else {
		derives = append(derives, "Repr", "DecidableEq")
	}
	if !zeroInst {
		derives = append(derives, "Inhabited")
	}
	if len(derives) > 0 {
		b.WriteString("  deriving " + strings.Join(derives, ", ") + "\n")
	}
	if zeroInst {
		self := leanName(s.Name.Name)
		if tparams != "" {
			var names []string
			for i := 0; i < obj.Type().(*types.Named).TypeParams().Len(); i++ {
				names = append(names, leanName(obj.Type().(*types.Named).TypeParams().At(i).Obj().Name()))
			}
			self = "(" + self + " " + strings.Join(names, " ") + ")"
		}
		fmt.Fprintf(&b, "\n/-- The zero value of `%s`: its fields have the zero values of Go, which `default` of a fixed array does not give (issue #388). -/\ninstance%s : Inhabited %s := ⟨{}⟩\n", s.Name.Name, tparams, self)
	}
	if len(selfPtr) == 1 {
		// The contract built-in length(p): the number of nodes in the chain.
		n, f := leanName(s.Name.Name), leanName(selfPtr[0])
		fmt.Fprintf(&b, "\n/-- The number of nodes in the chain from `p`, along `%s`: `length(p)` in a contract. -/\n", selfPtr[0])
		fmt.Fprintf(&b, "def %s.chainLength : Option %s → Nat\n  | none => 0\n  | some n => %s.chainLength n.%s + 1\n", n, n, n, f)
		b.WriteString("termination_by p => sizeOf p\ndecreasing_by cases n; simp; omega\n")
		fmt.Fprintf(&b, "\n@[simp, go_simp] theorem %s.chainLength_none : %s.chainLength none = 0 := by\n  rw [%s.chainLength]\n", n, n, n)
		fmt.Fprintf(&b, "\n@[simp, go_simp] theorem %s.chainLength_some (n : %s) :\n    %s.chainLength (some n) = %s.chainLength n.%s + 1 := by\n  rw [%s.chainLength]\n", n, n, n, n, f, n)
	}
	return b.String()
}

// constraintInstances gives the Lean instance binders for a type parameter:
// [Inhabited T] for the zero value, [DecidableEq T] for comparable, and
// also [GoOrdered T] for cmp.Ordered. Other constraints are not supported
// yet.
func (t *translator) constraintInstances(tp *types.TypeParam, at ast.Node) []string {
	n := leanName(tp.Obj().Name())
	out := []string{"[Inhabited " + n + "]"}
	iface, ok := tp.Constraint().Underlying().(*types.Interface)
	switch {
	case ok && iface.Empty():
	case ok && iface.NumMethods() == 0 && iface.IsComparable() &&
		types.Identical(tp.Constraint(), types.Universe.Lookup("comparable").Type()):
		out = append(out, "[DecidableEq "+n+"]")
	case isOrdered(tp):
		out = append(out, "[DecidableEq "+n+"]", "[GoOrdered "+n+"]")
	default:
		t.unsupported(at, "the constraint "+types.TypeString(tp.Constraint(), t.qualifier)+" (any, comparable and cmp.Ordered are supported)")
	}
	return out
}

// isOrdered tells if a type is a type parameter with the constraint
// cmp.Ordered. Its values have <, as the integer types and string have.
func isOrdered(ty types.Type) bool {
	tp, ok := ty.(*types.TypeParam)
	if !ok {
		return false
	}
	named, ok := tp.Constraint().(*types.Named)
	return ok && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "cmp" && named.Obj().Name() == "Ordered"
}

// containsMap tells if a type contains a map.
func containsMap(ty types.Type, seen map[types.Type]bool) bool {
	switch u := ty.(type) {
	case *types.Map:
		return true
	case *types.Pointer:
		return containsMap(u.Elem(), seen)
	case *types.Slice:
		return containsMap(u.Elem(), seen)
	case *types.Array:
		return containsMap(u.Elem(), seen)
	case *types.Named:
		if seen[u] {
			return false
		}
		seen[u] = true
		return containsMap(u.Underlying(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if containsMap(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// containsFunc tells if a value of the type holds a function value (issue
// #91): a function type, or a struct, an array, a slice, a map or a pointer
// with one. Lean has no Repr and no DecidableEq for a function, so a
// structure with one derives neither, and neither does a structure that
// holds it. Go cannot compare such a struct either.
func containsFunc(ty types.Type, seen map[types.Type]bool) bool {
	switch u := ty.(type) {
	case *types.Signature:
		return true
	case *types.Pointer:
		return containsFunc(u.Elem(), seen)
	case *types.Slice:
		return containsFunc(u.Elem(), seen)
	case *types.Array:
		return containsFunc(u.Elem(), seen)
	case *types.Map:
		return containsFunc(u.Key(), seen) || containsFunc(u.Elem(), seen)
	case *types.Alias:
		return containsFunc(types.Unalias(u), seen)
	case *types.Named:
		if seen[u] {
			return false
		}
		seen[u] = true
		return containsFunc(u.Underlying(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if containsFunc(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// containsFloat tells if a type contains a float: Lean has no DecidableEq
// for a Float, and Go compares floats by value (NaN != NaN), so the model
// cannot compare such a struct either.
func containsFloat(ty types.Type, seen map[types.Type]bool) bool {
	switch u := ty.(type) {
	case *types.Basic:
		return u.Info()&types.IsFloat != 0
	case *types.Pointer:
		return containsFloat(u.Elem(), seen)
	case *types.Slice:
		return containsFloat(u.Elem(), seen)
	case *types.Array:
		return containsFloat(u.Elem(), seen)
	case *types.Map:
		return containsFloat(u.Elem(), seen)
	case *types.Named:
		if seen[u] {
			return false
		}
		seen[u] = true
		return containsFloat(u.Underlying(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if containsFloat(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// containsRecursive tells if a type contains a struct type that contains
// itself through a pointer.
func containsRecursive(ty types.Type, seen map[types.Type]bool) bool {
	switch u := ty.(type) {
	case *types.Pointer:
		return containsRecursive(u.Elem(), seen)
	case *types.Slice:
		return containsRecursive(u.Elem(), seen)
	case *types.Array:
		return containsRecursive(u.Elem(), seen)
	case *types.Named:
		if on, ok := seen[u]; ok {
			return on
		}
		seen[u] = true // on the path to here
		found := containsRecursive(u.Underlying(), seen)
		seen[u] = false
		return found
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if containsRecursive(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// checkUnusedDirectives reports //lean: comments that the translator did not
// read, for example a contract in the wrong place.
func (t *translator) checkUnusedDirectives() {
	for _, f := range t.files {
		if t.fset.Position(f.Pos()).Filename == builtinsFile {
			continue
		}
		for _, g := range f.Comments {
			if t.used[g] {
				continue
			}
			for _, c := range g.List {
				if strings.HasPrefix(c.Text, "//lean:") {
					t.errorf(c.Pos(), "//lean: comment is not in the doc comment of a function or directly before a for loop, or before a function literal that the code only calls by the one name of its variable")
				}
			}
		}
	}
}

// pascal makes a Lean module name from a Go package name: my_pkg → MyPkg.
func pascal(s string) string {
	var b strings.Builder
	up := true
	for _, r := range s {
		if r == '_' {
			up = true
			continue
		}
		if up {
			b.WriteString(strings.ToUpper(string(r)))
			up = false
		} else {
			b.WriteRune(r)
		}
	}
	return b.String()
}

// recvNamed gives the named type of the receiver of a method (T for a
// receiver of type T or *T), or nil.
func recvNamed(sig *types.Signature) *types.Named {
	if sig.Recv() == nil {
		return nil
	}
	rt := sig.Recv().Type()
	if p, ok := rt.(*types.Pointer); ok {
		rt = p.Elem()
	}
	named, _ := types.Unalias(rt).(*types.Named)
	return named
}
