package translate

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"go/version"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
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
	GOARCH, GOAMD64, GOFLAGS, GOVERSION, CGO_ENABLED string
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
	cmd := exec.Command("go", "env", "-json", "GOARCH", "GOAMD64", "GOFLAGS", "GOVERSION", "CGO_ENABLED")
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

// checkStdBuild rejects the functions of the standard library whose models are
// not for the files that Go builds:
//   - encoding/json made with encoding/json/v2, the default of Go 1.27 and
//     GOEXPERIMENT=jsonv2 in Go 1.26: Marshal encodes an invalid byte of a
//     string in another way (issue #899);
//   - path/filepath for Windows, where the separator is not /.
//
// The files are not known in the golden tests.
func (t *translator) checkStdBuild() {
	why := map[string][2]string{}
	if p, ok := t.opts.goPackages["encoding/json"]; ok && slices.Contains(p.Imports, "encoding/json/v2") {
		why["encoding/json"] = [2]string{"encoding/json made with encoding/json/v2 (the default of Go 1.27, or GOEXPERIMENT=jsonv2): the model is for the first version, and the two do not give the same result for each input (issue #899)",
			"Build the program with GOEXPERIMENT=nojsonv2, and set it for go2lean too."}
	}
	if p, ok := t.opts.goPackages["path/filepath"]; ok && slices.Contains(p.GoFiles, "path_windows.go") {
		why["path/filepath"] = [2]string{"path/filepath for Windows: the model is for the separator / (the other platforms)",
			"Use package path if the paths have the separator /, or set GOOS to the platform that the program is for."}
	}
	if len(why) == 0 {
		return
	}
	for _, f := range t.files {
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			ast.Inspect(d, func(n ast.Node) bool {
				if id, ok := n.(*ast.Ident); ok {
					if fn, ok := t.info.Uses[id].(*types.Func); ok && fn.Pkg() != nil {
						if w, ok := why[fn.Pkg().Path()]; ok {
							t.unsupportedFix(id, fn.Pkg().Path()+"."+fn.Name()+" for this build", w[0], w[1])
						}
					}
				}
				return true
			})
		}
	}
}
