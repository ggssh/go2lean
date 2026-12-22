package diff

import (
	"bufio"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strings"
	"sync"

	"github.com/kitproj/go2lean/internal/translate"
)

// Opaque results (issues #149, #189, #326).
//
// Some models give a value that Go2Lean does not know: an `opaque` function
// (math.Pow, strconv.ParseFloat, time.Parse) whose compiled stand-in is a
// Go2Lean.placeholder. A result that reaches one is not what Go gives, so
// comparing it with Go is not a test of the model. Run does this instead:
//
//   - The Lean side prints "CALL i" on the standard error before each call,
//     and placeholder prints "GO2LEAN-PLACEHOLDER name" there, so Run knows
//     which placeholders each call reached (placeholdersByCall).
//   - A call that reached one, and whose results differ from Go's, is
//     reported as "model unknown" and not as a mismatch (Report.Unknown).
//     If its results are equal it is a comparison, as any other. A call
//     where one side panics (or exits) and the other returns is a mismatch,
//     unless the model stopped where Go returned and the call read an
//     input at run time (inputStop, issue #660).
//   - What the spec promises is still checked. A function can have
//     //diff:holds lines in its doc comment: a Go boolean expression of the
//     parameters (by name) and of the results r0, r1, … It is evaluated on the
//     results of Go for each call that does not panic, and a false value is a
//     mismatch (Report.Failed), whether the model is known or not.
//   - Report.Coverage says, for each model of the library that the package
//     reaches, how many calls reached it and how many compared a result with
//     Go. A model with no compared call is trusted without a check.

// callMarker is the line that the Lean side prints on the standard error
// before the call i.
const callMarker = "GO2LEAN-CALL "

// exactPlaceholders are the prefixes of the placeholders whose compiled
// value is meant to be what Go gives (a conversion out of range, the order of
// a map, the value that another goroutine wrote): a call that reaches one is
// compared with Go, as a call that reaches none. The others are values that
// the model does not know.
var exactPlaceholders = []string{"floatOut", "GoMap.", "shared", "bufferGrowMoves"}

// tieOrderModels are the models of the unstable sorts of Go (sort.Slice,
// sort.Sort, slices.SortFunc, slices.SortedFunc, sorted maps.Keys and
// maps.Values with a comparison). Go may order equal keys as it likes (issue
// #521: pdqsort gave [10 2 4 ...] where the Lean merge sort gives [2 4 6 ...]),
// so only the sorted permutation is promised, and a call that reaches one is
// never an exact comparison, whether the results are equal (by luck of this
// input) or not (a legitimate reordering of ties: not a difference). It gets
// the placeholder tieOrderPlaceholder. The stable sorts and the sorts of
// ordered basic values (sort.Ints, slices.Sort: equal keys are equal values)
// are not listed.
var tieOrderModels = map[string]bool{
	"Std.sortSlice": true, "Std.slicesSortFunc": true,
	"Std.mapsKeysSortedFunc": true, "Std.mapsValuesSortedFunc": true,
}

const tieOrderPlaceholder = "unstableSortTieOrder"

func tieOrderOfModels(models []string) []string {
	for _, m := range models {
		if tieOrderModels[m] {
			return []string{tieOrderPlaceholder}
		}
	}
	return nil
}

func exactPlaceholder(name string) bool {
	for _, p := range exactPlaceholders {
		if strings.HasPrefix(name, p) {
			return true
		}
	}
	return false
}

// placeholdersByCall gives, for each of the n calls, the unknown placeholders
// (not exactPlaceholders) that it reached, from the standard error of the
// Lean side, and the input placeholders (inputPlaceholders) that it printed.
//
// An input placeholder is printed at each call that reads the input
// (placeholderAt). Before issue #660 it was computed once, so only the first
// call that read it had it: the first list keeps that, so that the calls
// whose results agree are classified as they were, and the second list has
// each call that read an input.
func placeholdersByCall(stderr string, n int) (phs, inputs [][]string) {
	phs = make([][]string, n)
	inputs = make([][]string, n)
	cur := -1
	seen := map[string]bool{}
	seenInput := map[string]bool{}
	firstInput := map[string]bool{}
	sc := bufio.NewScanner(strings.NewReader(stderr))
	sc.Buffer(nil, 1<<24)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if rest, ok := strings.CutPrefix(line, callMarker); ok {
			fmt.Sscanf(rest, "%d", &cur)
			seen = map[string]bool{}
			seenInput = map[string]bool{}
			continue
		}
		name, ok := strings.CutPrefix(line, placeholderLine)
		if !ok || cur < 0 || cur >= n || exactPlaceholder(name) {
			continue
		}
		if inputPlaceholders[name] {
			if !seenInput[name] {
				seenInput[name] = true
				inputs[cur] = append(inputs[cur], name)
			}
			if firstInput[name] {
				continue
			}
			firstInput[name] = true
		}
		if !seen[name] {
			seen[name] = true
			phs[cur] = append(phs[cur], name)
		}
	}
	return phs, inputs
}

// An Unknown is a call whose result the model does not know: the Lean model
// reached a value that is opaque, and its result is not Go's.
type Unknown struct {
	Call         string
	Placeholders []string
	Go           string
	Lean         string
}

// Coverage is what run-diff did for a model of the library, such as
// Std.mathPow, in the functions of a package that reach it.
type Coverage struct {
	Reached  int // calls of a function that reaches the model
	Compared int // of them, calls whose result agreed with Go's
	Unknown  int // calls that reached an opaque value: not compared
	Differed int // calls whose result differed from Go's
}

var stdName = regexp.MustCompile(`\bStd\.[A-Za-z0-9_]+`)
var identRe = regexp.MustCompile(`[A-Za-z_][A-Za-z0-9_.']*`)

// funcBodies gives the Lean definition of each function of the package in
// the model: from "def Name" up to the next doc comment.
func funcBodies(res *translate.Result) map[string]string {
	body := map[string]string{}
	gen := res.Gen
	for _, fn := range res.Funcs {
		// "def Name" up to the next definition.
		short := fn.Name
		start := -1
		for _, kw := range []string{"\ndef ", "\ndef private ", "\npartial def "} {
			if i := strings.Index(gen, kw+short+" "); i >= 0 {
				start = i + 1
				break
			}
			if i := strings.Index(gen, kw+short+"\n"); i >= 0 {
				start = i + 1
				break
			}
		}
		if start < 0 {
			continue
		}
		end := strings.Index(gen[start+1:], "\n/--")
		if end < 0 {
			end = len(gen) - start - 1
		}
		body[fn.Name] = gen[start : start+1+end]
	}
	return body
}

// ignoresParams tells if the Lean definition of fn uses none of its
// parameters (the receiver included). The compiler then evaluates its body
// once for all the calls (it reduces it to a function of a dummy argument,
// and the interpreter of the harness computes that once), so a placeholder
// that it reaches is printed at the first call only. Every call of such a
// function computes the same model, so run-diff gives each call the
// placeholders of the first one (issue #660).
func ignoresParams(body string, fn translate.Func) bool {
	if i := strings.Index(body, ":="); i >= 0 {
		body = body[i:]
	}
	used := map[string]bool{}
	for _, id := range identRe.FindAllString(body, -1) {
		used[id[:strings.IndexByte(id+".", '.')]] = true
	}
	for _, p := range fn.Params {
		if used[p] || (strings.ContainsAny(p, "«»") && strings.Contains(body, p)) {
			return false
		}
	}
	return true
}

// modelsReached gives, for each function of the package, the models of the
// library (Std.xxx) that it uses, with the functions that it calls.
func modelsReached(res *translate.Result) map[string][]string {
	body := funcBodies(res)
	direct := map[string]map[string]bool{}
	calls := map[string][]string{}
	for name, b := range body {
		direct[name] = map[string]bool{}
		for _, m := range stdName.FindAllString(b, -1) {
			if m != "Std.WP" && !strings.HasPrefix(m, "Std.WP.") {
				direct[name][m] = true
			}
		}
		for _, id := range identRe.FindAllString(b, -1) {
			id = strings.TrimPrefix(id, res.Namespace+".")
			if _, ok := body[id]; ok && id != name {
				calls[name] = append(calls[name], id)
			}
		}
	}
	out := map[string][]string{}
	for name := range body {
		set := map[string]bool{}
		visited := map[string]bool{}
		var walk func(string)
		walk = func(f string) {
			if visited[f] {
				return
			}
			visited[f] = true
			for m := range direct[f] {
				set[m] = true
			}
			for _, g := range calls[f] {
				walk(g)
			}
		}
		walk(name)
		for m := range set {
			out[name] = append(out[name], m)
		}
		sort.Strings(out[name])
	}
	return out
}

// compare fills the report from the results of Go and of Lean.
func (r *Report) compare(leanDir string, res *translate.Result, calls []call, goOut, leanOut map[int]string, goFails map[int][]string, phs, inputs [][]string) {
	reach := modelsReached(res)
	bodies := funcBodies(res)
	if r.Coverage == nil {
		r.Coverage = map[string]*Coverage{}
	}
	earlier := map[string][]string{}   // the placeholders of an equal call
	earlierIn := map[string][]string{} // and the inputs that it read
	for i, c := range calls {
		r.Calls++
		g, gok := goOut[i]
		l, lok := leanOut[i]
		if !gok {
			g = "<no result>"
		}
		if !lok {
			l = "<no result>"
		}
		l, stop := cutStop(l)
		name := callString(c.fn, c.args)
		ph, in := phs[i], inputs[i]
		// The compiler can reuse a pure call and print its placeholders
		// only once. A call using the current package state may take a
		// different branch even with the same arguments.
		if !res.State || (!c.fn.Heap && c.scn == nil) {
			key := c.fn.Name + "\x00" + name
			if b, ok := bodies[c.fn.Name]; ok && ignoresParams(b, c.fn) {
				// One model for all the arguments: the placeholders of
				// the first call are those of each call.
				key = c.fn.Name
			}
			if len(ph) == 0 {
				ph = earlier[key]
			} else {
				earlier[key] = ph
			}
			if len(in) == 0 {
				in = earlierIn[key]
			} else {
				earlierIn[key] = in
			}
		}
		ph = mergeNames(ph, stop)
		ph = mergeNames(ph, fixedOfModels(leanDir, reach[c.fn.Name]))
		ph = mergeNames(ph, tieOrderOfModels(reach[c.fn.Name]))
		for _, f := range goFails[i] {
			r.Failed = append(r.Failed, Mismatch{Call: name, Go: g, Lean: "//diff:holds " + f})
		}
		// A panic is never the same as a result, even one with an unknown
		// text (same matches unknownText with any text, also "panic").
		agree := gok && lok && !outcomeDiffers(g, l) && same(g, l)
		if !agree {
			// The inputs that this call read: their stand-ins are not
			// what Go read.
			ph = mergeNames(ph, in)
		}
		if !agree && len(ph) == 0 {
			// A module outside the repository: the fixed placeholders of
			// the library that it requires (issue #647).
			ph = fixedOfModels(libraryDir(leanDir), reach[c.fn.Name])
		}
		var kind int // 0: compared and agrees, 1: differs, 2: unknown
		switch {
		case agree:
		case !gok || !lok || len(ph) == 0 || (outcomeDiffers(g, l) && !inputStop(g, l, in) && !recursionStop(ph)):
			// Go panics and the model returns, or the reverse: a
			// difference (issue #660), unless the model stopped where Go
			// returned and this call read an input, or it reached a
			// recursive call whose measure does not get smaller.
			kind = 1
			r.Mismatches = append(r.Mismatches, Mismatch{Call: name, Go: g, Lean: l})
		default:
			kind = 2
			r.Unknown = append(r.Unknown, Unknown{Call: name, Placeholders: ph, Go: g, Lean: l})
		}
		if len(ph) > 0 && agree {
			// The stand-in happens to give Go's value: not a comparison of
			// the model, since the value is not known.
			kind = 2
			r.Unknown = append(r.Unknown, Unknown{Call: name, Placeholders: ph, Go: g, Lean: l})
		}
		for _, m := range reach[c.fn.Name] {
			cv := r.Coverage[m]
			if cv == nil {
				cv = &Coverage{}
				r.Coverage[m] = cv
			}
			cv.Reached++
			switch kind {
			case 0:
				cv.Compared++
			case 1:
				cv.Differed++
			case 2:
				cv.Unknown++
			}
		}
	}
}

// cutStop splits the result of the model that diffResult' printed: a panic
// of a recursive call whose measure does not get smaller has the name of its
// placeholder after translate.StopPrefix, which no panic of the program has,
// and no string: the harness escapes its control characters. The panic is part of the value, so the name is there also in
// a call that uses a value that Lean computed before (a function with no
// parameters, or a closed term of another package), where the placeholder is
// not printed again.
//
// It does not see such a value in a call that returns, which takes an Error
// method that stops (see recursionStop). If Go does not return there, that
// call is reported as a difference: run-diff does not guess that a call
// reached the recursion, since that would hide a true difference.
func cutStop(l string) (string, []string) {
	if name, ok := strings.CutPrefix(l, "panic "+translate.StopPrefix); ok {
		return "panic", []string{name}
	}
	return l, nil
}

// Untested gives the models that the package reaches and that no call
// compared with Go, sorted.
func (r *Report) Untested() []string {
	var out []string
	for m, c := range r.Coverage {
		if c.Compared == 0 {
			out = append(out, m)
		}
	}
	sort.Strings(out)
	return out
}

// PrintCoverage writes the coverage of each model of the library.
func (r *Report) PrintCoverage(w io.Writer) {
	var names []string
	for m := range r.Coverage {
		names = append(names, m)
	}
	sort.Strings(names)
	fmt.Fprintf(w, "  coverage of %d models of the library: calls that reached it, compared with Go, unknown, different\n", len(names))
	for _, m := range names {
		c := r.Coverage[m]
		note := ""
		if c.Compared == 0 {
			note = "  <- no compared call: trusted without a check"
		}
		fmt.Fprintf(w, "    %-34s %4d %4d %4d %4d%s\n", m, c.Reached, c.Compared, c.Unknown, c.Differed, note)
	}
}

// CheckBaseline reads the file that names the models that must have a
// compared call (one name each, # starts a comment), and gives those that
// have none in this report: a model that was covered and dropped to zero.
func (r *Report) CheckBaseline(file string) ([]string, error) {
	names, err := ReadBaseline(file)
	if err != nil {
		return nil, err
	}
	var bad []string
	for _, m := range names {
		// A model that the package does not reach is not a regression of it.
		if c, ok := r.Coverage[m]; ok && c.Compared == 0 {
			bad = append(bad, m)
		}
	}
	return bad, nil
}

// ReadBaseline reads the names of a baseline file.
func ReadBaseline(file string) ([]string, error) {
	b, err := os.ReadFile(file)
	if err != nil {
		return nil, err
	}
	var names []string
	for _, l := range strings.Split(string(b), "\n") {
		if i := strings.Index(l, "#"); i >= 0 {
			l = l[:i]
		}
		if l = strings.TrimSpace(l); l != "" {
			names = append(names, l)
		}
	}
	return names, nil
}

// BaselineText gives the baseline of the report: the models with a compared call.
func (r *Report) BaselineText() string {
	var names []string
	for m, c := range r.Coverage {
		if c.Compared > 0 {
			names = append(names, m)
		}
	}
	sort.Strings(names)
	return "# Models of the library that run-diff compared with Go (go2lean run-diff -coverage-write).\n" + strings.Join(names, "\n") + "\n"
}

// failures gives the //diff:holds properties that were false, by call.
func failures(out []byte) map[int][]string {
	m := map[int][]string{}
	for _, line := range strings.Split(string(out), "\n") {
		rest, ok := strings.CutPrefix(strings.TrimSpace(line), "FAIL ")
		if !ok {
			continue
		}
		num, val, _ := strings.Cut(rest, " ")
		var i int
		if _, err := fmt.Sscanf(num, "%d", &i); err == nil {
			m[i] = append(m[i], val)
		}
	}
	return m
}

const holdsPrefix = "//diff:holds "

// readHolds reads the //diff:holds lines of the doc comments of the functions
// and methods of the package in dir, by the Lean name of the function (F or
// T.M).
func readHolds(dir string) map[string][]string {
	fset := token.NewFileSet()
	files, _ := filepath.Glob(filepath.Join(dir, "*.go"))
	out := map[string][]string{}
	for _, f := range files {
		if strings.HasSuffix(f, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(fset, f, nil, parser.ParseComments)
		if err != nil {
			continue
		}
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Doc == nil {
				continue
			}
			name := fd.Name.Name
			if fd.Recv != nil && len(fd.Recv.List) == 1 {
				t := fd.Recv.List[0].Type
				if st, ok := t.(*ast.StarExpr); ok {
					t = st.X
				}
				if id, ok := t.(*ast.Ident); ok {
					name = id.Name + "." + name
				}
			}
			for _, c := range fd.Doc.List {
				if e, ok := strings.CutPrefix(c.Text, holdsPrefix); ok {
					out[name] = append(out[name], strings.TrimSpace(e))
				}
			}
		}
	}
	return out
}

// goHolds gives the Go code that checks the //diff:holds properties of a call
// on its results r0, r1, …, with the parameters by name.
func goHolds(sig *types.Signature, holds []string) string {
	if len(holds) == 0 {
		return ""
	}
	q := func(p *types.Package) string {
		if p == testPkg {
			return ""
		}
		return p.Name()
	}
	var decl, call []string
	for i, p := range allParams(sig) {
		n := p.Name()
		if n == "" || n == "_" {
			n = fmt.Sprintf("_p%d", i)
		}
		t := types.TypeString(p.Type(), q)
		decl = append(decl, n+" "+t)
		call = append(call, fmt.Sprintf("a%d", i))
	}
	for i := 0; i < sig.Results().Len(); i++ {
		decl = append(decl, fmt.Sprintf("r%d %s", i, types.TypeString(sig.Results().At(i).Type(), q)))
		call = append(call, fmt.Sprintf("r%d", i))
	}
	var b strings.Builder
	fmt.Fprintf(&b, "\t\tfunc(%s) {\n", strings.Join(decl, ", "))
	for i := range decl {
		parts := strings.Fields(decl[i])
		fmt.Fprintf(&b, "\t\t\t_ = %s\n", parts[0])
	}
	for _, h := range holds {
		fmt.Fprintf(&b, "\t\t\tif !(%s) {\n\t\t\t\tgo2leanFailed = append(go2leanFailed, %q)\n\t\t\t}\n", h, h)
	}
	fmt.Fprintf(&b, "\t\t}(%s)\n", strings.Join(call, ", "))
	return b.String()
}

// printUnknown writes the model unknown calls: for each opaque value, the
// number of calls and the first.
func (r *Report) printUnknown(w io.Writer) {
	by := map[string][]Unknown{}
	for _, u := range r.Unknown {
		for _, p := range u.Placeholders {
			by[p] = append(by[p], u)
		}
	}
	var names []string
	for p := range by {
		names = append(names, p)
	}
	sort.Strings(names)
	for _, p := range names {
		u := by[p][0]
		fmt.Fprintf(w, "  model unknown (%s): %d calls, such as %s\n    Go:   %s\n    Lean: %s\n", p, len(by[p]), u.Call, u.Go, u.Lean)
	}
}

// The compiled model prints a placeholder when it computes it, but the
// compiler computes a closed term once, when the program starts, before the
// first call, so the lines of the Lean side do not say which calls reached
// it. A stand-in that ignores the arguments of its definition uses
// placeholderOn, whose compiled code reads them, so it is printed at each
// call that reaches it (#660), as long as the code that calls it is not a
// closed term: the harness turns those off in the model of the package
// under test (noClosedTerms), but not in the packages that it imports
// (#761), and a function that uses none of its parameters is computed once
// (ignoresParams). What is left closed in the library are the constants of the
// library (osArgs, environList, flagArgList, flagParseExit), which have no
// arguments: the fixed placeholders. libOpaque finds them in the source of
// the library: the models (Std.xxx) that use a placeholder directly or
// through the definitions that they use, with the names of the
// placeholders, and which placeholders are fixed. A call of a function that
// uses a fixed one is unknown even if it skips the branch. The other
// placeholders count only when printed for the call. For example, exact %d
// formatting does not print the sprintfOther marker (#660, #674), and a call
// that skips strconv.ParseFloat does not print parseFloatValue.
// A call where Go panics and the model returns, or the reverse, is a
// difference unless the model stopped where Go returned and the call read an
// input at run time (inputStop).

var (
	libOpaqueMu    sync.Mutex
	libOpaqueCache = map[string]libInfo{}
)

// libInfo is what libOpaque reads from the library: the placeholders that
// each definition reaches, and the fixed placeholders.
type libInfo struct {
	reach map[string][]string
	// fixed are the placeholders that do not depend on the arguments of
	// the definition that has them (opaque c : T := placeholder "x" ...):
	// the compiled model computes them once, when the program starts, so
	// the lines of the Lean side do not say which calls reached them
	// (osArgs). TestFixedPlaceholders lists them: a stand-in of a function
	// uses placeholderOn instead (#660).
	fixed map[string]bool
}

var declStart = regexp.MustCompile(`^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*(def|opaque|abbrev|theorem|lemma|instance|structure|inductive|class|axiom|example|namespace|end|section)\b\s*([A-Za-z_«][^\s:({\[]*)?`)
var simpleIdent = regexp.MustCompile(`[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*`)
var placeholderName = regexp.MustCompile(`placeholder(?:At|On)?\s*"([^"]+)"`)

// libOpaque gives, by the last part of the name of a definition of the
// library in leanDir, the placeholders that it reaches (not the exact ones).
func libOpaque(leanDir string) libInfo {
	libOpaqueMu.Lock()
	defer libOpaqueMu.Unlock()
	if m, ok := libOpaqueCache[leanDir]; ok {
		return m
	}
	m := computeLibOpaque(leanDir)
	libOpaqueCache[leanDir] = m
	return m
}

// libraryDir is the directory of the Go2Lean library for the Lake project
// leanDir: leanDir itself (the go2lean repository), or the package that the
// project requires as "go2lean" (a path in lakefile.toml, or a downloaded
// .lake/packages/go2lean). A module outside the repository has no Go2Lean
// in leanDir, so the placeholders of the models that its calls reach are
// unknown from the usual lookup. They are read from here only for a call
// whose results differ from Go's (see compare): a call that agrees stays a
// comparison, as it was.
func libraryDir(leanDir string) string {
	has := func(d string) bool {
		_, err := os.Stat(filepath.Join(d, "Go2Lean"))
		return err == nil
	}
	if has(leanDir) {
		return leanDir
	}
	if b, err := os.ReadFile(filepath.Join(leanDir, "lakefile.toml")); err == nil {
		inGo2lean := false
		for _, l := range strings.Split(string(b), "\n") {
			l = strings.TrimSpace(l)
			if l == "[[require]]" {
				inGo2lean = false
			}
			if l == `name = "go2lean"` {
				inGo2lean = true
			}
			if rest, ok := strings.CutPrefix(l, "path = "); ok && inGo2lean {
				d := strings.Trim(strings.TrimSpace(rest), `"`)
				if !filepath.IsAbs(d) {
					d = filepath.Join(leanDir, d)
				}
				if has(d) {
					return d
				}
			}
		}
	}
	if d := filepath.Join(leanDir, ".lake", "packages", "go2lean"); has(d) {
		return d
	}
	return leanDir
}

func computeLibOpaque(leanDir string) libInfo {
	files, _ := filepath.Glob(filepath.Join(leanDir, "Go2Lean", "*.lean"))
	sub, _ := filepath.Glob(filepath.Join(leanDir, "Go2Lean", "*", "*.lean"))
	files = append(files, sub...)
	uses := map[string]map[string]bool{}  // definition -> the names it mentions
	seeds := map[string]map[string]bool{} // definition -> placeholders in its body
	fixed := map[string]bool{}            // placeholder -> fixed in each definition so far
	flush := func(name string, body []string) {
		if name == "" {
			return
		}
		text := strings.Join(body, "\n")
		for _, m := range placeholderName.FindAllStringSubmatchIndex(text, -1) {
			p := text[m[2]:m[3]]
			f, seen := fixed[p]
			fixed[p] = (f || !seen) && placeholderFixed(text, m[0], m[1])
		}
		// The names in the type are not uses of a value, and x.f is a field.
		if i := strings.Index(text, ":="); i >= 0 {
			text = text[i:]
		}
		last := name[strings.LastIndex(name, ".")+1:]
		if uses[last] == nil {
			uses[last] = map[string]bool{}
		}
		for _, id := range simpleIdent.FindAllString(text, -1) {
			if strings.Contains(id, ".") && id[0] >= 'a' && id[0] <= 'z' {
				continue
			}
			uses[last][id[strings.LastIndex(id, ".")+1:]] = true
		}
		for _, p := range placeholderName.FindAllStringSubmatch(text, -1) {
			if !exactPlaceholder(p[1]) {
				if seeds[last] == nil {
					seeds[last] = map[string]bool{}
				}
				seeds[last][p[1]] = true
			}
		}
	}
	for _, f := range files {
		b, err := os.ReadFile(f)
		if err != nil {
			continue
		}
		name := ""
		var body []string
		for _, l := range strings.Split(string(b), "\n") {
			if m := declStart.FindStringSubmatch(l); m != nil {
				flush(name, body)
				name, body = "", nil
				switch m[1] {
				case "def", "opaque", "abbrev":
					name = m[2]
					body = []string{l}
				}
				continue
			}
			if strings.HasPrefix(l, "/-") {
				// A doc comment ends the definition before it.
				flush(name, body)
				name, body = "", nil
				continue
			}
			if name != "" {
				body = append(body, l)
			}
		}
		flush(name, body)
	}
	// The placeholders that each definition reaches: a fixed point.
	reach := map[string]map[string]bool{}
	for d, s := range seeds {
		reach[d] = map[string]bool{}
		for p := range s {
			reach[d][p] = true
		}
	}
	for changed := true; changed; {
		changed = false
		for d, us := range uses {
			for u := range us {
				for p := range reach[u] {
					if reach[d] == nil {
						reach[d] = map[string]bool{}
					}
					if !reach[d][p] {
						reach[d][p] = true
						changed = true
					}
				}
			}
		}
	}
	out := map[string][]string{}
	for d, s := range reach {
		for p := range s {
			out[d] = append(out[d], p)
		}
		sort.Strings(out[d])
	}
	for p, f := range fixed {
		if !f {
			delete(fixed, p)
		}
	}
	return libInfo{reach: out, fixed: fixed}
}

var binderRe = regexp.MustCompile(`[({\[]\s*([A-Za-z_][A-Za-z0-9_']*(?:\s+[A-Za-z_][A-Za-z0-9_']*)*)\s*:`)
var funBinderRe = regexp.MustCompile(`\bfun\b([^=]*)=>`)
var letBinderRe = regexp.MustCompile(`\blet\s+([A-Za-z_][A-Za-z0-9_']*)`)
var matchArmRe = regexp.MustCompile(`\|\s*([^=|]*)=>`)

// placeholderFixed tells if the placeholder at text[start:end], in the
// definition text, does not depend on the arguments: no name that the
// definition binds (a parameter, a fun, a let or a match) is in the text
// after it. A name that is not a variable (a type) makes it depend: the
// placeholder is then known only from what a call printed, which is the
// stricter rule (issue #660).
func placeholderFixed(text string, start, end int) bool {
	before := text[:start]
	bound := map[string]bool{}
	add := func(span string) {
		for _, id := range simpleIdent.FindAllString(span, -1) {
			if id != "_" && id != "fun" {
				bound[id] = true
			}
		}
	}
	for _, m := range binderRe.FindAllStringSubmatch(before, -1) {
		add(m[1])
	}
	for _, re := range []*regexp.Regexp{funBinderRe, letBinderRe, matchArmRe} {
		for _, m := range re.FindAllStringSubmatch(text, -1) {
			add(m[1])
		}
	}
	for _, id := range simpleIdent.FindAllString(text[end:], -1) {
		if bound[id] || bound[id[:strings.IndexByte(id+".", '.')]] {
			return false
		}
	}
	return true
}

// fixedOfModels gives the fixed placeholders that the models (Std.xxx)
// reach: those that the lines of the Lean side cannot attribute to a call.
func fixedOfModels(leanDir string, models []string) []string {
	lib := libOpaque(leanDir)
	set := map[string]bool{}
	for _, m := range models {
		for _, p := range lib.reach[strings.TrimPrefix(m, "Std.")] {
			if lib.fixed[p] {
				set[p] = true
			}
		}
	}
	var out []string
	for p := range set {
		out = append(out, p)
	}
	sort.Strings(out)
	return out
}

// abnormal tells if a result is an end of the call other than a return: a
// panic, an exit, a fatal error of the run time or a call that never ends.
func abnormal(s string) bool {
	return s == "panic" || s == "fatal" || s == "hang" || strings.HasPrefix(s, "exit ")
}

// outcomeDiffers tells if one result is a return and the other is not, or
// if they end the call in different ways (a panic and an exit).
func outcomeDiffers(g, l string) bool {
	return abnormal(g) != abnormal(l) || (abnormal(g) && g != l)
}

// inputStop tells if a difference in how the call ended can come from an
// input that the model does not know: the model panicked or exited, Go
// returned, and this call read an input at run time (in). A model that
// returns where Go panics is never excused: no stand-in explains it away,
// and it is the difference that can make a proof unsound.
func inputStop(g, l string, in []string) bool {
	return len(in) > 0 && abnormal(l) && !abnormal(g)
}

// recursionStop tells if the model reached a recursive call whose
// //lean:decreases measure does not get smaller (issue #797). Go can return,
// panic or never end there, and the model does not say: a proof must show
// that there is no such call. The model can also return after it: the text of
// an error is a default value if its Error method stops (GoM.valueD).
func recursionStop(ph []string) bool {
	return slices.ContainsFunc(ph, translate.IsNotDecreasing)
}

// inputPlaceholders are the stand-ins of an input at a tick: what a program
// reads from a reader, a file or the clock, what a writer or the logger does
// (the count, the error, a stop of the program), and the network. They are
// printed at each call that reads the input (Go2Lean.placeholderAt), so
// run-diff knows which calls read one. The stand-in is not what Go read, so
// the model of such a call can panic where Go returns: that call is model
// unknown (inputStop). Any other call where one side panics and the other
// returns is a difference (issue #660). The environment, the arguments and
// the flags (envText, osArgs, flagText, …) are not here: their stand-ins
// have no tick and are computed once, so a call cannot show that it read
// one (issue #673).
var inputPlaceholders = map[string]bool{
	"ioError": true, "fileBytes": true, "statInfo": true, "getwdText": true, "uidAt": true, "gidAt": true,
	"readerBytes": true, "readerCount": true, "readerByte": true, "readerStop": true, "readerAbort": true,
	"flagNamesAt": true, "nowTime": true, "sinceValue": true, "untilValue": true,
	"writerStop": true, "writerCount": true, "writerError": true,
	"formattedBytes": true, "printedOperands": true, "copyOutcome": true, "writeStringOutcome": true,
	"loggerFlagsAt": true, "loggerPrefixAt": true, "loggerWriterAt": true,
	"logAbortAt": true, "logPanicAt": true, "interfaceTable": true,
}

// mergeNames gives the sorted union of two lists of names.
func mergeNames(a, b []string) []string {
	set := map[string]bool{}
	for _, x := range a {
		set[x] = true
	}
	for _, x := range b {
		set[x] = true
	}
	var out []string
	for x := range set {
		out = append(out, x)
	}
	sort.Strings(out)
	return out
}
