package translate

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/scanner"
	"go/token"
	"go/types"
	"go/version"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// The build that the model is for (issue #858). A proof is about the files
// that the go command builds, so the go command is the one that selects them:
// it knows the tags of GOFLAGS, the settings of `go env -w`, GOEXPERIMENT and
// the level of the architecture (GOAMD64), and the version of Go, which can
// be another one than the Go that go2lean was built with. go/build does not.
//
// The files are listed with cgo off, as go2lean cannot read a file with
// `import "C"`. If the program is built with cgo on and that selects other
// files, there is an error (checkCgoFiles). So is a flag in GOFLAGS that
// changes the code after the files are selected (checkGoFlags), and a
// platform that the model is not for (checkPlatform).

// cgoOff is the environment of a go command that lists the files of a model.
func cgoOff() []string { return append(os.Environ(), "CGO_ENABLED=0") }

// goSettings are the settings of go env that the model depends on.
type goSettings struct {
	GOARCH, GOAMD64, GOFLAGS, GOVERSION, GOWORK, CGO_ENABLED string

	// dir is the directory of the package that the build is for. A dependency
	// has the settings of this package.
	dir string
}

// CheckBuild gives an error if the model is not for the build that the go
// command makes in dir. Run CheckGoVersion before it.
func CheckBuild(dir string) error {
	_, err := checkBuild(dir)
	return err
}

// checkBuild is CheckBuild, and gives the settings.
func checkBuild(dir string) (goSettings, error) {
	var s goSettings
	cmd := exec.Command("go", "env", "-json", "GOARCH", "GOAMD64", "GOFLAGS", "GOVERSION", "GOWORK", "CGO_ENABLED")
	cmd.Dir = dir
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return s, fmt.Errorf("go env: %v\n%s", err, stderr.String())
	}
	if err := json.Unmarshal(out, &s); err != nil {
		return s, fmt.Errorf("go env: %v", err)
	}
	if err := checkPlatform(s); err != nil {
		return s, err
	}
	return s, checkGoFlags(s.GOFLAGS)
}

// checkPlatform rejects an architecture whose int is not 64 bits (int is
// Int64 in the model), and amd64 with a Go that fuses x*y + z there into one
// operation with one rounding, which the model does not (issue #898). The
// compiler does so for GOAMD64=v3 from Go 1.25 on, and not in Go 1.24: the rule
// `ADDS(S|D) (MULS(S|D) x y) z` of cmd/compile/internal/ssa/_gen/AMD64.rules.
func checkPlatform(s goSettings) error {
	sizes := types.SizesFor("gc", s.GOARCH)
	if sizes == nil || sizes.Sizeof(types.Typ[types.Int]) != 8 {
		return fmt.Errorf("GOARCH=%s: the model is for an int of 64 bits, and a proof would not hold for this architecture. Set GOARCH to one with an int of 64 bits, such as amd64 or arm64", s.GOARCH)
	}
	// GOVERSION can have more words: go1.26.0 X:jsonv2.
	v, _, _ := strings.Cut(s.GOVERSION, " ")
	if s.GOARCH == "amd64" && (s.GOAMD64 == "v3" || s.GOAMD64 == "v4") && (!version.IsValid(v) || version.Compare(v, "go1.25") >= 0) {
		return fmt.Errorf("GOAMD64=%s with %s: the compiler can fuse x*y + z of floats into one operation with one rounding, which the model does not, so a proof would not hold (issue #898). Build the program with GOAMD64=v2 or v1, and set it for go2lean too", s.GOAMD64, s.GOVERSION)
	}
	return nil
}

// buildFlags are the flags of GOFLAGS that do not change what the code
// does, or that only select files, which go list sees too. GOFLAGS can have
// flags of each go command, and a command ignores those of the others.
var buildFlags = map[string]bool{
	// These select the files and the modules.
	"tags": true, "mod": true, "modfile": true,
	// These do not change what the program does.
	"a": true, "buildmode": true, "buildvcs": true, "count": true, "cover": true, "covermode": true, "coverpkg": true,
	"coverprofile": true, "exec": true, "failfast": true, "installsuffix": true, "ldflags": true,
	"linkshared": true, "modcacherw": true, "p": true, "parallel": true, "pgo": true, "pkgdir": true, "short": true,
	"timeout": true, "trimpath": true, "v": true, "vet": true, "work": true, "x": true,
	// These are of go test and go vet, or change only what is printed.
	"bench": true, "benchmem": true, "benchtime": true, "blockprofile": true, "blockprofilerate": true, "cpu": true,
	"cpuprofile": true, "e": true, "fullpath": true, "fuzz": true, "fuzzminimizetime": true, "fuzztime": true, "json": true,
	"list": true, "memprofile": true, "memprofilerate": true, "mutexprofile": true, "mutexprofilefraction": true,
	"outputdir": true, "run": true, "shuffle": true, "skip": true, "trace": true,
	// With the values of checkGoFlags.
	"asmflags": true, "gcflags": true,
}

// checkGoFlags rejects a flag of GOFLAGS that can change the code or what it
// does, such as -overlay, -gcflags=-B (no bounds checks), -gcflags=-lang and
// -ldflags=-X, which gives a string variable another value. An unknown flag
// can be one of a newer Go that does the same.
func checkGoFlags(goflags string) error {
	reject := func(flag string) error {
		return fmt.Errorf("GOFLAGS has %s: the program can then do something else than its source files say, which are what the model is made from (issue #858). Remove it from GOFLAGS (go env GOFLAGS)", flag)
	}
	for _, flag := range splitFlags(goflags) {
		name, value, _ := strings.Cut(strings.TrimPrefix(strings.TrimPrefix(flag, "-"), "-"), "=")
		if !buildFlags[name] {
			switch name {
			case "race", "msan", "asan":
				return fmt.Errorf("GOFLAGS has %s: go2lean reads the files that Go builds with cgo off, and %s needs cgo on most platforms and can select other files (the build tag %s). Run go2lean without it", flag, flag, name)
			case "overlay", "toolexec", "compiler", "gccgoflags":
				return reject(flag)
			}
			return fmt.Errorf("GOFLAGS has %s: go2lean does not know this flag, and it could change what the program does. Run go2lean without it if it does not", flag)
		}
		switch name {
		case "gcflags", "asmflags":
			ok := gcFlag
			if name == "asmflags" {
				ok = asmFlag
			}
			// The value can start with a package pattern: all=-N -l.
			if pattern, rest, ok := strings.Cut(value, "="); ok && !strings.HasPrefix(pattern, "-") {
				value = rest
			}
			for _, w := range strings.Fields(value) {
				if !ok.MatchString(w) {
					return reject(flag)
				}
			}
		case "ldflags":
			if strings.Contains(value, "-X") || strings.Contains(value, "@") { // @file has more flags
				return reject(flag)
			}
		}
	}
	return nil
}

// gcFlag and asmFlag match the flags of the compiler and of the assembler that
// do not change what the code does: no optimizations, no inlining, and text
// to print.
var (
	gcFlag  = regexp.MustCompile(`^-(N|l|S|m|m=\d+)$`)
	asmFlag = regexp.MustCompile(`^-(S|trimpath(=.*)?)$`)
)

// splitFlags splits GOFLAGS as the go command does: at spaces, and a flag can
// be in single or double quotes, with no escapes.
func splitFlags(s string) []string {
	var out []string
	for {
		s = strings.TrimLeft(s, " \t\n\r")
		if s == "" {
			return out
		}
		if q := s[0]; q == '\'' || q == '"' {
			flag, rest, _ := strings.Cut(s[1:], string(q))
			out, s = append(out, flag), rest
			continue
		}
		i := strings.IndexAny(s, " \t\n\r")
		if i < 0 {
			i = len(s)
		}
		out, s = append(out, s[:i]), s[i:]
	}
}

// checkCgoFiles gives an error if a package of the program has other files
// with cgo on. pkgs are the packages with cgo off. The standard library is
// not checked: its functions have models of their own.
func checkCgoFiles(dir string, pkgs []listedPackage) error {
	on, err := runGoList(dir, os.Environ(), "-e", "-deps", "-json=ImportPath,Standard,GoFiles,CgoFiles", ".")
	if err != nil {
		return err
	}
	off := map[string][]string{}
	for _, p := range pkgs {
		off[p.ImportPath] = p.GoFiles
	}
	for _, p := range on {
		if p.Standard {
			continue
		}
		files := slices.Concat(p.GoFiles, p.CgoFiles)
		slices.Sort(files)
		without, ok := off[p.ImportPath]
		if ok && slices.Equal(files, slices.Sorted(slices.Values(without))) {
			continue
		}
		for _, f := range files {
			if !slices.Contains(without, f) {
				return cgoError(p.ImportPath, f, "only")
			}
		}
		for _, f := range without {
			if !slices.Contains(files, f) {
				return cgoError(p.ImportPath, f, "not")
			}
		}
	}
	return nil
}

func cgoError(pkg, file, when string) error {
	return fmt.Errorf("package %s has the file %s %s with cgo on, and go2lean reads the files with cgo off, so the model would not be the one of the program. If you build the program with cgo off, run go2lean with CGO_ENABLED=0 too", pkg, file, when)
}

// ErrNoGoFiles is the error when a directory has no Go files to build.
var ErrNoGoFiles = errors.New("no Go files")

// GoFiles gives the paths of the Go files of the package in dir that
// `go build` uses, as go list gives them: not the test files, and not the
// files that a build constraint (a //go:build line or a _GOOS or _GOARCH
// file name) excludes for the current settings, with the tags of GOFLAGS.
// Files that import "C" are excluded, as when cgo is off.
func GoFiles(dir string) ([]string, error) {
	pkgs, err := runGoList(dir, cgoOff(), "-e", "-json=GoFiles,Error", ".")
	if err != nil {
		return nil, err
	}
	if len(pkgs) != 1 {
		return nil, fmt.Errorf("go list: %d packages in %s", len(pkgs), dir)
	}
	p := pkgs[0]
	if len(p.GoFiles) > 0 {
		return joinFiles(dir, p.GoFiles), nil
	}
	if p.Error != nil && !strings.Contains(p.Error.Err, "no Go files") && !strings.Contains(p.Error.Err, "no non-test Go files") && !strings.Contains(p.Error.Err, "build constraints exclude all Go files") {
		return nil, fmt.Errorf("go list: %s", p.Error.Err)
	}
	return nil, fmt.Errorf("%s: %w", dir, ErrNoGoFiles)
}

func joinFiles(dir string, names []string) []string {
	out := make([]string, len(names))
	for i, n := range names {
		out[i] = filepath.Join(dir, n)
	}
	return out
}

// readDir reads the Go files of the package in dir that GoFiles gives.
func readDir(dir string) (map[string][]byte, error) {
	// The go command could switch to the newer Go of the module.
	if err := CheckGoVersion(dir); err != nil {
		return nil, err
	}
	names, err := GoFiles(dir)
	if err != nil {
		// go list can fail for a flag that CheckBuild gives a reason for.
		if err := CheckBuild(dir); err != nil {
			return nil, err
		}
		return nil, err
	}
	return readFiles(names)
}

// readPackage reads the Go files of the package path, which go list gave.
func (o *Options) readPackage(path string) (map[string][]byte, error) {
	p, ok := o.goPackages[path]
	if !ok || p.Dir == "" {
		return nil, fmt.Errorf("the files of package %s are not known", path)
	}
	if len(p.GoFiles) == 0 {
		return nil, fmt.Errorf("%s: %w", p.Dir, ErrNoGoFiles)
	}
	return readFiles(joinFiles(p.Dir, p.GoFiles))
}

func readFiles(names []string) (map[string][]byte, error) {
	srcs := map[string][]byte{}
	for _, n := range names {
		b, err := os.ReadFile(n)
		if err != nil {
			return nil, err
		}
		srcs[n] = b
	}
	return srcs, nil
}

// runGoList runs go list with args in dir.
func runGoList(dir string, env []string, args ...string) ([]listedPackage, error) {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return nil, err
	}
	cmd := exec.Command("go", append([]string{"list"}, args...)...)
	cmd.Dir, cmd.Env = abs, env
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

// sharedLoopVars tells if all the iterations of a loop at pos share its
// variables: before Go 1.22, in the go line of the module or in the
// //go:build line of the file (`//go:build go1.21`), which wins. The go
// command takes no version before Go 1.21 from a //go:build line.
func (t *translator) sharedLoopVars(pos token.Pos) bool {
	v := t.goVersion
	i := slices.IndexFunc(t.files, func(f *ast.File) bool { return f.FileStart <= pos && pos < f.FileEnd })
	if i >= 0 && t.files[i].GoVersion != "" {
		v = t.files[i].GoVersion
	}
	return v != "" && version.Compare(v, "go1.22") < 0
}

// embedded gives the variables that a //go:embed line gives a value. The line
// is for the next variable after it, also with blank lines and other comments
// between them, so it is not always in the doc comment of the variable.
func (t *translator) embedded() map[*ast.ValueSpec]bool {
	out := map[*ast.ValueSpec]bool{}
	for _, f := range t.files {
		var lines []token.Pos
		for _, g := range f.Comments {
			for _, c := range g.List {
				if strings.HasPrefix(c.Text, "//go:embed") {
					lines = append(lines, c.Pos())
				}
			}
		}
		for _, d := range f.Decls {
			g, ok := d.(*ast.GenDecl)
			if !ok || g.Tok != token.VAR {
				continue
			}
			for _, s := range g.Specs {
				if len(lines) > 0 && lines[0] < s.Pos() {
					out[s.(*ast.ValueSpec)] = true
					lines = slices.DeleteFunc(lines, func(p token.Pos) bool { return p < s.Pos() })
				}
			}
		}
	}
	return out
}

// stdBuild says why the model of a function of the standard library is not for
// the build: what, and what the user can do.
type stdBuild struct{ why, fix string }

// urlLimit is the GODEBUG setting for the number of parameters of a query.
const urlLimit = "urlmaxqueryparams"

// stdBuilds gives the packages of the standard library whose models are not for
// the build:
//   - encoding/json made with encoding/json/v2, the default of Go 1.27 and
//     GOEXPERIMENT=jsonv2 in Go 1.26: Marshal encodes an invalid byte of a
//     string in another way (issue #899);
//   - path/filepath for Windows, where the separator is not /, and for Plan 9,
//     where a path that starts with # is absolute (issue #904);
//   - net/url with a Go that the model was not compared with (issue #903). The
//     differences between the versions before that are in the model (Url.lean).
//
// The build is not known in the golden tests.
func (t *translator) stdBuilds() map[string]stdBuild {
	if t.stdBuild != nil {
		return t.stdBuild
	}
	out := map[string]stdBuild{}
	t.stdBuild = out
	if p, ok := t.opts.goPackages["encoding/json"]; ok && slices.Contains(p.Imports, "encoding/json/v2") {
		out["encoding/json"] = stdBuild{"encoding/json made with encoding/json/v2 (the default of Go 1.27, or GOEXPERIMENT=jsonv2): the model is for the first version, and the two do not give the same result for each input (issue #899)",
			"Build the program with GOEXPERIMENT=nojsonv2, and set it for go2lean too."}
	}
	if p, ok := t.opts.goPackages["path/filepath"]; ok && !slices.Contains(p.GoFiles, "path_unix.go") {
		out["path/filepath"] = stdBuild{"path/filepath for Windows or Plan 9: the model is for the other platforms, where the separator is / and an absolute path starts with it",
			"Use package path if the paths have the separator /, or set GOOS to the platform that the program is for."}
	}
	if _, ok := t.opts.goPackages["net/url"]; ok {
		if v := t.opts.settings.GOVERSION; !urlVersion(v) {
			out["net/url"] = stdBuild{fmt.Sprintf("net/url of %s: the model is for Go %s to %s, and another version can give another result (issue #903)", v, urlFirst, urlLast),
				"Use one of these versions (GOTOOLCHAIN, or the toolchain line of go.mod)."}
		}
	}
	return out
}

// urlFirst and urlLast are the versions of Go that the model of net/url was
// compared with (TestURLVersions). Read the changes of net/url in a new version,
// and its GODEBUG settings, before you change urlLast.
const urlFirst, urlLast = "1.24", "1.28"

// urlVersion tells if the model of net/url is for the version of go env
// GOVERSION.
func urlVersion(v string) bool {
	v, _, _ = strings.Cut(v, " ") // go1.26.0 X:jsonv2
	lang := version.Lang(v)
	return version.Compare(lang, "go"+urlFirst) >= 0 && version.Compare(lang, "go"+urlLast) <= 0
}

// urlLimitIn gives the place that names the GODEBUG setting urlLimit, or "":
// the environment, or a file of the module. A godebug line of go.mod or go.work,
// a //go:debug line of the main package and a call of os.Setenv can set it, and
// go2lean does not know which main package the program has, so any file with
// the name counts.
func (t *translator) urlLimitIn() string {
	if t.urlLimit == nil {
		where := t.findURLLimit()
		t.urlLimit = &where
	}
	return *t.urlLimit
}

func (t *translator) findURLLimit() string {
	if strings.Contains(os.Getenv("GODEBUG"), urlLimit) {
		return "GODEBUG"
	}
	dir := t.opts.settings.dir
	if dir == "" {
		return ""
	}
	names := func(path string) bool {
		b, err := os.ReadFile(path)
		return err == nil && bytes.Contains(b, []byte(urlLimit))
	}
	files := []string{t.opts.settings.GOWORK}
	for _, flag := range splitFlags(t.opts.settings.GOFLAGS) {
		if name, value, _ := strings.Cut(strings.TrimLeft(flag, "-"), "="); name == "modfile" {
			files = append(files, value)
		}
	}
	for _, f := range files {
		if f == "" {
			continue
		}
		if !filepath.IsAbs(f) {
			f = filepath.Join(dir, f)
		}
		if names(f) {
			return f
		}
	}
	_, _, gomod := goModVersion(dir)
	if gomod == "" {
		return ""
	}
	if names(gomod) {
		return gomod
	}
	found := ""
	walkModule(filepath.Dir(gomod), func(path, name string) {
		if found == "" && isProgramFile(name) && names(path) {
			found = path
		}
	})
	return found
}

// changesGODEBUG gives a place of the module, without the tests, that can change
// GODEBUG while the program runs, or "" (setsGODEBUG).
func (t *translator) changesGODEBUG() string {
	if t.setGODEBUG == nil {
		where := t.findSetGODEBUG()
		t.setGODEBUG = &where
	}
	return *t.setGODEBUG
}

func (t *translator) findSetGODEBUG() string {
	dir := t.opts.settings.dir
	if dir == "" {
		return ""
	}
	_, _, gomod := goModVersion(dir)
	if gomod == "" {
		return ""
	}
	root, found := filepath.Dir(gomod), ""
	walkModule(root, func(path, name string) {
		if found != "" || !isProgramFile(name) {
			return
		}
		src, err := os.ReadFile(path)
		if err != nil {
			return
		}
		if line := setsGODEBUG(src); line > 0 {
			if rel, err := filepath.Rel(root, path); err == nil {
				path = rel
			}
			found = fmt.Sprintf("%s:%d", filepath.ToSlash(path), line)
		}
	})
	return found
}

// setsGODEBUG gives the first line of a Go file that can change GODEBUG while
// the program runs, or 0: the name Clearenv; the name Setenv or Unsetenv, unless
// it is a call whose first argument is a string literal other than "GODEBUG"; or a
// //go:linkname line that names one of them. Another key can be GODEBUG: a
// constant, a parameter that gets the name in another package, or data that the
// program reads. The names can be of any package (os, syscall, a testing.T, a
// function of the module), as this reads only the tokens.
func setsGODEBUG(src []byte) int {
	var sc scanner.Scanner
	file := token.NewFileSet().AddFile("", -1, len(src))
	sc.Init(file, src, nil, scanner.ScanComments)
	next := func() (token.Pos, token.Token, string) {
		for {
			pos, tok, lit := sc.Scan()
			if tok != token.COMMENT || strings.HasPrefix(lit, "//go:linkname") {
				return pos, tok, lit
			}
		}
	}
	for pos, tok, lit := next(); tok != token.EOF; pos, tok, lit = next() {
		switch {
		case tok == token.COMMENT:
			l := strings.ToLower(lit)
			if strings.Contains(l, "setenv") || strings.Contains(l, "clearenv") {
				return file.Line(pos)
			}
		case tok == token.IDENT && lit == "Clearenv":
			return file.Line(pos)
		case tok == token.IDENT && (lit == "Setenv" || lit == "Unsetenv"):
			_, paren, _ := next()
			_, str, key := next()
			_, end, _ := next()
			if s, err := strconv.Unquote(key); paren != token.LPAREN || str != token.STRING || end != token.COMMA && end != token.RPAREN || err != nil || s == "GODEBUG" {
				return file.Line(pos)
			}
		}
	}
	return 0
}

// checkStdBuild rejects the functions of the standard library that the code
// names and whose models are not for the build (checkStdUse). The body of a
// trusted function has no model.
func (t *translator) checkStdBuild() {
	if _, url := t.opts.goPackages["net/url"]; !url && len(t.stdBuilds()) == 0 {
		return
	}
	for _, f := range t.files {
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			ast.Inspect(d, func(n ast.Node) bool {
				if id, ok := n.(*ast.Ident); ok {
					t.checkStdUse(t.info.Uses[id], id)
				}
				return true
			})
		}
	}
}

// checkStdUses is checkStdBuild for the names of a contract, also of a trusted
// function: the contract has the model of a function (issue #904). at is the
// directive.
func (t *translator) checkStdUses(uses map[*ast.Ident]types.Object, at token.Pos) bool {
	ids := slices.SortedFunc(maps.Keys(uses), func(a, b *ast.Ident) int { return int(a.Pos() - b.Pos()) })
	ok := true
	for _, id := range ids {
		if t.checkStdUse(uses[id], &ast.Ident{NamePos: at}) {
			ok = false
		}
	}
	return ok
}

// checkStdUse records an error if obj is a function whose model is not for the
// build, and tells if it is: a function of a package of stdBuilds, a query of
// net/url with another limit of the parameters, or url.Parse or a query in a
// program that can change GODEBUG while it runs (issue #903). In the model, two
// calls of url.Parse with one string have the same result, also where it is not
// known.
func (t *translator) checkStdUse(obj types.Object, at ast.Node) bool {
	fn, ok := obj.(*types.Func)
	if !ok || fn.Pkg() == nil {
		return false
	}
	path := fn.Pkg().Path()
	name := path + "." + funcKey(fn)
	b, ok := t.stdBuilds()[path]
	query, setting := name == "net/url.ParseQuery" || name == "net/url.URL.Query", "urlstrictcolons"
	if query {
		setting = urlLimit
	}
	if !ok && query {
		if where := t.urlLimitIn(); where != "" {
			b, ok = stdBuild{fmt.Sprintf("a query of net/url with %s, which %s names: the model is for the limit of Go, 10000 parameters (issue #903)", urlLimit, where),
				"Remove the setting."}, true
		}
	}
	if !ok && (name == "net/url.Parse" || query) {
		if where := t.changesGODEBUG(); where != "" {
			b, ok = stdBuild{fmt.Sprintf("%s in a program that can change GODEBUG while it runs (%s: Clearenv, or a Setenv or Unsetenv whose key is \"GODEBUG\" or not a string literal): the setting %s changes the result (issue #903)",
				strings.TrimPrefix(name, "net/"), where, setting),
				"Set GODEBUG outside the program, or with a //go:debug line, and write the key of each Setenv and Unsetenv as a string literal."}, true
		}
	}
	if !ok {
		return false
	}
	t.unsupportedFix(at, name+" for this build", b.why, b.fix)
	return true
}
