package diff

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"sort"
	"strconv"
	"strings"
	"time"

	"github.com/kitproj/go2lean/internal/translate"
)

// The differential test of concurrent programs (//lean:system functions).
//
// The Lean side computes each reachable state of the model, and the outcomes
// in them (Conc.outcomes): a panic, a deadlock, a data race, an Add of a
// WaitGroup in a race with a Wait, and the end of main with the values of its
// variables. The Go side runs the program many times: with and without the
// race detector, with more than one GOMAXPROCS, with random delays before the
// statements, and with each statement and each pair of them slow in turn, so
// that the goroutines interleave in many ways. Each outcome
// of Go must be one that the model has.
//
// It samples schedules, so it can show that a model is wrong, and never that
// it is right. An outcome of the model that no run of Go has is not an error:
// the report lists it as not seen.

// SystemReport is the result for one concurrent program.
type SystemReport struct {
	Name   string
	States int // the reachable states of the model
	Runs   int // the runs in Go
	Race   int // how many of them had the race detector
	// Seen are the outcomes of the runs in Go, and Unseen the outcomes of the
	// model that no run has.
	Seen, Unseen []string
	// Mismatches are the outcomes of Go that the model does not have.
	Mismatches []Mismatch
	// Skipped says why the test did not compare, if it did not.
	Skipped string
	// Undefined says why the outcomes were not compared, although the program
	// ran: with a data race Go permits each outcome.
	Undefined string
	// NoRace says why no run had the race detector.
	NoRace string
}

func (r SystemReport) print(w io.Writer, dir string) {
	fmt.Fprintf(w, "%s: system %s: ", dir, r.Name)
	if r.Skipped != "" {
		fmt.Fprintf(w, "not compared: %s\n", r.Skipped)
		return
	}
	if r.Undefined != "" {
		fmt.Fprintf(w, "not compared: %s (%d runs in Go, %d of them with the race detector)\n", r.Undefined, r.Runs, r.Race)
	} else {
		fmt.Fprintf(w, "%d runs in Go, %d of them with the race detector, against %d states of the model: %d different\n",
			r.Runs, r.Race, r.States, len(r.Mismatches))
	}
	fmt.Fprintf(w, "  seen in Go: %s\n", strings.Join(r.Seen, ", "))
	if len(r.Unseen) > 0 {
		fmt.Fprintf(w, "  in the model and not seen in Go: %s\n", strings.Join(r.Unseen, ", "))
	}
	if r.NoRace != "" {
		fmt.Fprintf(w, "  no race detector: %s\n", r.NoRace)
	}
	for _, m := range r.Mismatches {
		fmt.Fprintf(w, "  %s\n    Go:   %s\n    Lean: %s\n", m.Call, strings.ReplaceAll(m.Go, "\n", "\n          "), m.Lean)
	}
}

// The outcomes. In Go a race is a report of the race detector, and a hang is a
// run that neither ends nor gives an error in time.
const (
	sysEnd      = "end"
	sysPanic    = "panic"
	sysDeadlock = "deadlock"
	sysRace     = "race"
	sysWGRace   = "waitgroup" // of the model only
	sysForever  = "forever"   // of the model only
	sysHang     = "hang"      // of Go only
)

// systemStates is the limit for the states of a model. A model with more is
// not compared.
const systemStates = 50000

// sysModel is the outcomes of a system in the model.
type sysModel struct {
	states int
	more   bool // the model has more than systemStates states
	has    map[string]bool
	ends   []sysModelEnd
}

// sysModelEnd is a state where main is at its end: the texts of the variables
// of main, and of the cells.
type sysModelEnd struct{ locals, cells []string }

// undefined says that a run of the program has no defined behaviour in Go:
// each outcome is possible.
func (m sysModel) undefined() bool { return m.has[sysRace] || m.has[sysWGRace] }

func (m sysModel) names() string {
	var out []string
	for k := range m.has {
		out = append(out, k)
	}
	sort.Strings(out)
	return strings.Join(out, ", ")
}

// excludes says that the model does not have the outcome of a run in Go.
func (m sysModel) excludes(outcome string) bool {
	if m.undefined() {
		return false
	}
	if outcome == sysHang {
		return !m.has[sysDeadlock] && !m.has[sysForever]
	}
	return !m.has[outcome]
}

// endOK says that the model has an end of main where the variables have these
// values. The variables of main are compared together. Each cell is compared
// alone: Go does not read two of them at one time.
func (m sysModel) endOK(vars []translate.SystemVar, vals []string) (string, bool) {
	if m.undefined() {
		return "", true
	}
	locals := func(e sysModelEnd) bool {
		for i, v := range vars {
			if !v.Cell && (v.Slot >= len(e.locals) || e.locals[v.Slot] != vals[i]) {
				return false
			}
		}
		return true
	}
	if !slices.ContainsFunc(m.ends, locals) {
		return "the variables", false
	}
	for i, v := range vars {
		if v.Cell && !slices.ContainsFunc(m.ends, func(e sysModelEnd) bool { return e.cell(v.Slot) == vals[i] }) {
			return v.Name, false
		}
	}
	return "", true
}

// cell gives the text of the cell whose address the local slot has.
func (e sysModelEnd) cell(slot int) string {
	if slot >= len(e.locals) {
		return ""
	}
	a, err := strconv.Atoi(e.locals[slot])
	if err != nil || a < 1 || a > len(e.cells) {
		return ""
	}
	return e.cells[a-1]
}

// runSystems compares each concurrent program of the package with its model.
func runSystems(dir string, res *translate.Result, opts Options) ([]SystemReport, error) {
	if len(res.SystemRuns) == 0 || opts.Runs < 0 {
		return nil, nil
	}
	models, err := systemModels(res, opts.LeanDir)
	if err != nil {
		return nil, err
	}
	return compareSystems(dir, res, models, opts.Runs)
}

// compareSystems runs the systems in Go, each one runs times, and compares
// them with the outcomes of their models.
func compareSystems(dir string, res *translate.Result, models map[string]sysModel, runs int) ([]SystemReport, error) {
	if runs == 0 {
		runs = 200
	}
	tmp, err := os.MkdirTemp("", "go2lean-systems")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(tmp)
	plain := filepath.Join(tmp, "plain.test")
	if err := buildSystems(dir, res, tmp, plain, false); err != nil {
		return nil, err
	}
	raceBin, noRace := filepath.Join(tmp, "race.test"), ""
	if err := buildSystems(dir, res, tmp, raceBin, true); err != nil {
		// The program builds, so the race detector is what is missing: it
		// needs cgo, a C compiler and a platform that has it.
		noRace = strings.SplitN(err.Error(), "\n", 2)[0]
	}
	var out []SystemReport
	for i, sys := range res.SystemRuns {
		m := models[sys.Lean]
		rep := SystemReport{Name: sys.Name, States: m.states, NoRace: noRace}
		if m.more {
			rep.Skipped = fmt.Sprintf("the model has more than %d states", systemStates)
			out = append(out, rep)
			continue
		}
		switch {
		case m.has[sysRace]:
			rep.Undefined = "the model has a data race"
		case m.has[sysWGRace]:
			rep.Undefined = "the model has an Add of a WaitGroup in a race with a Wait"
		}
		c := &sysCompare{sys: sys, index: i, model: m, rep: &rep, seen: map[string]bool{}, told: map[string]bool{}}
		n := runs
		if noRace == "" {
			n = runs - runs/2
		}
		if err := c.run(plain, dir, n, false); err != nil {
			return nil, err
		}
		if noRace == "" && len(rep.Mismatches) == 0 {
			if err := c.run(raceBin, dir, runs/2, true); err != nil {
				return nil, err
			}
		}
		c.finish()
		out = append(out, rep)
	}
	return out, nil
}

// systemModels computes the outcomes of the systems in Lean.
func systemModels(res *translate.Result, leanDir string) (map[string]sysModel, error) {
	var src strings.Builder
	src.WriteString(res.Gen)
	src.WriteString("\ndef main : IO Unit := do\n")
	for _, sys := range res.SystemRuns {
		fmt.Fprintf(&src, "  Go2Lean.Conc.outcomes %q %s.%s.system %d\n", sys.Lean, res.Namespace, sys.Lean, systemStates)
	}
	tmp, err := os.MkdirTemp("", "go2lean-systems")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(tmp)
	file := filepath.Join(tmp, "Systems.lean")
	if err := os.WriteFile(file, []byte(src.String()), 0o644); err != nil {
		return nil, err
	}
	cmd := exec.Command("lake", "env", "lean", "--run", file)
	cmd.Dir = leanDir
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("lean: %v\n%s%s", err, out, stderr.String())
	}
	models := map[string]sysModel{}
	for _, line := range strings.Split(string(out), "\n") {
		f := strings.Fields(line)
		if len(f) < 3 || f[0] != "OUTCOME" {
			continue
		}
		m, ok := models[f[1]]
		if !ok {
			m.has = map[string]bool{}
		}
		switch {
		case f[2] == "states" && len(f) == 4:
			m.states, _ = strconv.Atoi(f[3])
		case f[2] == "more":
			m.more = true
		case f[2] == sysEnd && len(f) == 5:
			m.has[sysEnd] = true
			m.ends = append(m.ends, sysModelEnd{locals: splitList(f[3]), cells: splitList(f[4])})
		default:
			m.has[f[2]] = true
		}
		models[f[1]] = m
	}
	for _, sys := range res.SystemRuns {
		if models[sys.Lean].states == 0 {
			return nil, fmt.Errorf("no states of the system %s:\n%s", sys.Name, out)
		}
	}
	return models, nil
}

// splitList gives the elements of the text of a list, [1,[2,3],4].
func splitList(s string) []string {
	s = strings.TrimSuffix(strings.TrimPrefix(s, "["), "]")
	if s == "" {
		return nil
	}
	var out []string
	depth, from := 0, 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '[':
			depth++
		case ']':
			depth--
		case ',':
			if depth == 0 {
				out = append(out, s[from:i])
				from = i + 1
			}
		}
	}
	return append(out, s[from:])
}

// buildSystems builds the test binary that runs the systems. An overlay
// replaces the Go files of the systems with copies that have a delay before
// each statement, and a report of the variables at each end of a system.
func buildSystems(dir string, res *translate.Result, tmp, bin string, race bool) error {
	files := map[string]string{}
	write := func(path string, content []byte) error {
		abs, err := filepath.Abs(path)
		if err != nil {
			return err
		}
		f := filepath.Join(tmp, fmt.Sprintf("%s%d.go", filepath.Base(bin), len(files)))
		files[abs] = f
		return os.WriteFile(f, content, 0o644)
	}
	inserts := map[string][]insertion{}
	site := 0
	sites := make([][]int, len(res.SystemRuns)) // of the statements of each system
	offsets := map[string][]int{}               // of the statements of a file
	first := map[string]int{}                   // the site of the first one
	for i, sys := range res.SystemRuns {
		for _, name := range sys.Files {
			if _, ok := inserts[name]; !ok {
				ins, err := yields(name, &site)
				if err != nil {
					return err
				}
				inserts[name] = ins
				first[name] = site - len(ins) + 1
				for _, in := range ins {
					offsets[name] = append(offsets[name], in.offset)
				}
			}
		}
		for _, b := range sys.Bodies {
			for j, at := range offsets[b.File] {
				if b.From < at && at < b.To {
					sites[i] = append(sites[i], first[b.File]+j)
				}
			}
		}
		// The body of a function literal is also in the one of its function.
		slices.Sort(sites[i])
		sites[i] = slices.Compact(sites[i])
		for k, end := range sys.Ends {
			call := fmt.Sprintf("go2leanEnd(%d, %d", i, k)
			for _, v := range end.Vars {
				if v.Cell && race {
					// The read can be a race that the program does not have.
					call += ", go2leanNone{}"
					continue
				}
				call += ", " + v.Name
			}
			// The ; is for a } on the line of the last statement.
			inserts[end.File] = append(inserts[end.File], insertion{end.Offset, ";" + call + "); "})
		}
	}
	if err := write(filepath.Join(dir, "zz_go2lean_systems_test.go"), []byte(systemsTest(res, sites))); err != nil {
		return err
	}
	for name, ins := range inserts {
		src, err := os.ReadFile(name)
		if err != nil {
			return err
		}
		sort.SliceStable(ins, func(i, j int) bool { return ins[i].offset < ins[j].offset })
		var b bytes.Buffer
		at := 0
		for _, in := range ins {
			b.Write(src[at:in.offset])
			b.WriteString(in.text)
			at = in.offset
		}
		b.Write(src[at:])
		if err := write(name, b.Bytes()); err != nil {
			return err
		}
	}
	overlay, _ := json.Marshal(map[string]any{"Replace": files})
	ov := bin + ".json"
	if err := os.WriteFile(ov, overlay, 0o644); err != nil {
		return err
	}
	args := []string{"test", "-c", "-vet=off", "-overlay", ov, "-o", bin}
	if race {
		args = append(args, "-race")
	}
	cmd := exec.Command("go", append(args, ".")...)
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		return fmt.Errorf("%s\ngo test -c: %v", bytes.TrimSpace(out), err)
	}
	return nil
}

// insertion is text to put in a file at an offset.
type insertion struct {
	offset int
	text   string
}

// yields gives a call of go2leanYield for each statement of the file, on the
// line of the statement, so that the positions of the program stay.
func yields(name string, site *int) ([]insertion, error) {
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, name, nil, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	var out []insertion
	add := func(list []ast.Stmt) {
		for _, s := range list {
			if _, empty := s.(*ast.EmptyStmt); empty {
				continue
			}
			*site++
			out = append(out, insertion{fset.PositionFor(s.Pos(), false).Offset, fmt.Sprintf("go2leanYield(%d); ", *site)})
		}
	}
	ast.Inspect(f, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.SwitchStmt:
			for _, c := range n.Body.List {
				add(c.(*ast.CaseClause).Body)
			}
		case *ast.TypeSwitchStmt:
			for _, c := range n.Body.List {
				add(c.(*ast.CaseClause).Body)
			}
		case *ast.SelectStmt:
			for _, c := range n.Body.List {
				add(c.(*ast.CommClause).Body)
			}
		case *ast.BlockStmt:
			for _, s := range n.List {
				switch s.(type) {
				case *ast.CaseClause, *ast.CommClause:
					return true // the body of a switch or a select
				}
			}
			add(n.List)
		}
		return true
	})
	return out, nil
}

// systemsTest is the test file that runs one system, in a process of its own.
func systemsTest(res *translate.Result, sites [][]int) string {
	var b strings.Builder
	fmt.Fprintf(&b, "package %s\n%s", res.Package.Name(), systemsHelpers)
	b.WriteString("var go2leanSystems = []func(){")
	for _, sys := range res.SystemRuns {
		b.WriteString(sys.Name + ", ")
	}
	fmt.Fprintf(&b, "}\n\nvar go2leanSites = %#v\n", sites)
	b.WriteString("\nvar go2leanStrings = map[string]int{\"\": 0")
	if len(res.SystemRuns) > 0 {
		for s, n := range res.SystemRuns[0].Strings {
			fmt.Fprintf(&b, ", %q: %d", s, n)
		}
	}
	b.WriteString("}\n")
	return b.String()
}

// systemsHelpers runs a system many times in one process: a goroutine that a
// run leaves behind can still panic in a later one, as it can in the model. A
// deadlock, a panic and a race end the process.
//
// Nothing here may put one goroutine of the program before another one, or the
// race detector would miss races: go2leanMode is written only between the
// runs, the generator of math/rand/v2 has no lock, and time.Sleep and
// runtime.Gosched order nothing.
const systemsHelpers = `
import (
	go2leanfmt "fmt"
	go2leanrand "math/rand/v2"
	go2leanos "os"
	go2leanreflect "reflect"
	go2leanruntime "runtime"
	go2leansort "sort"
	go2leanstrconv "strconv"
	go2leanstrings "strings"
	go2leanatomic "sync/atomic"
	go2leantesting "testing"
	go2leantime "time"
)

// go2leanMode is the delays of the run: the low 2 bits say how many, the next
// 24 are a statement that is slow in this run, and the rest is one that is
// slower. An outcome often needs both: a Wait after the Add of a goroutine, and
// before its Done.
var go2leanMode go2leanatomic.Int64

// go2leanStart is the start of the run, and go2leanDelay the time after it
// with no more delays: a program with a long loop would never end. Only the
// code between the runs writes go2leanStart.
var go2leanStart go2leanatomic.Int64

const go2leanDelay = 100 * go2leantime.Millisecond

func go2leanLate() bool {
	return go2leantime.Now().UnixNano()-go2leanStart.Load() > int64(go2leanDelay)
}

func go2leanYield(site int) {
	mode := go2leanMode.Load()
	slow := 0
	switch int64(site) {
	case mode >> 26:
		slow = 1000
	case mode >> 2 & (1<<24 - 1):
		slow = 200
	}
	if slow > 0 {
		if !go2leanLate() {
			go2leantime.Sleep(go2leantime.Duration(slow/2+go2leanrand.IntN(slow)) * go2leantime.Microsecond)
		}
		return
	}
	n := 0
	switch mode & 3 {
	case 1:
		n = 8
	case 2:
		n = 2
	case 3:
		n = 32
	}
	if n == 0 || go2leanrand.IntN(n) != 0 || go2leanLate() {
		return
	}
	switch go2leanrand.IntN(8) {
	case 0:
		go2leantime.Sleep(go2leantime.Duration(go2leanrand.IntN(20)) * go2leantime.Microsecond)
	default:
		go2leanruntime.Gosched()
	}
}

type go2leanNone struct{}

// go2leanSeen has the ends that this process has printed. Only the goroutine
// that runs the system uses it.
var go2leanSeen = map[string]bool{}

func go2leanEnd(sys, end int, vals ...interface{}) {
	parts := []string{"END", go2leanstrconv.Itoa(end)}
	for _, v := range vals {
		if _, none := v.(go2leanNone); none {
			parts = append(parts, "-")
			continue
		}
		parts = append(parts, go2leanText(go2leanreflect.ValueOf(v)))
	}
	if s := go2leanstrings.Join(parts, " "); !go2leanSeen[s] {
		go2leanSeen[s] = true
		go2leanfmt.Println(s)
	}
}

// go2leanText writes a value as Conc.Val.text writes its model.
func go2leanText(v go2leanreflect.Value) string {
	switch v.Kind() {
	case go2leanreflect.Bool:
		if v.Bool() {
			return "1"
		}
		return "0"
	case go2leanreflect.String:
		if n, ok := go2leanStrings[v.String()]; ok {
			return go2leanstrconv.Itoa(n)
		}
		return go2leanstrings.ReplaceAll(go2leanstrconv.Quote(v.String()), " ", "_")
	case go2leanreflect.Slice, go2leanreflect.Array:
		var parts []string
		for i := 0; i < v.Len(); i++ {
			parts = append(parts, go2leanText(v.Index(i)))
		}
		return "[" + go2leanstrings.Join(parts, ",") + "]"
	case go2leanreflect.Struct:
		var parts []string
		for i := 0; i < v.NumField(); i++ {
			parts = append(parts, go2leanText(v.Field(i)))
		}
		return "[" + go2leanstrings.Join(parts, ",") + "]"
	case go2leanreflect.Map:
		if v.IsNil() {
			return "0"
		}
		var entries [][2]string
		for _, k := range v.MapKeys() {
			entries = append(entries, [2]string{go2leanText(k), go2leanText(v.MapIndex(k))})
		}
		go2leansort.Slice(entries, func(i, j int) bool {
			a, _ := go2leanstrconv.Atoi(entries[i][0])
			b, _ := go2leanstrconv.Atoi(entries[j][0])
			return a < b
		})
		var parts []string
		for _, e := range entries {
			parts = append(parts, "["+e[0]+","+e[1]+"]")
		}
		return "[" + go2leanstrings.Join(parts, ",") + "]"
	case go2leanreflect.Int, go2leanreflect.Int8, go2leanreflect.Int16, go2leanreflect.Int32, go2leanreflect.Int64:
		return go2leanstrconv.FormatInt(v.Int(), 10)
	default:
		return go2leanstrconv.FormatUint(v.Uint(), 10)
	}
}

func TestGo2LeanSystem(t *go2leantesting.T) {
	sys, _ := go2leanstrconv.Atoi(go2leanos.Getenv("GO2LEAN_SYSTEM"))
	runs, _ := go2leanstrconv.Atoi(go2leanos.Getenv("GO2LEAN_RUNS"))
	before, _ := go2leanstrconv.Atoi(go2leanos.Getenv("GO2LEAN_BEFORE"))
	limit, _ := go2leantime.ParseDuration(go2leanos.Getenv("GO2LEAN_LIMIT"))
	first := go2leantime.Now()
	for i := 0; i < runs && (i == 0 || go2leantime.Since(first) < limit); i++ {
		go2leanfmt.Println("RUN")
		mode := int64(go2leanrand.IntN(4))
		// Three of four runs have slow statements: first each statement alone,
		// and then each pair in both orders.
		if k, sites := before+i, go2leanSites[sys]; k%4 != 0 && len(sites) > 0 {
			k -= k/4 + 1
			n := len(sites)
			mode |= int64(sites[k%n])<<2 | int64(sites[(k+k/n)%n])<<26
		}
		go2leanMode.Store(mode)
		go2leanStart.Store(go2leantime.Now().UnixNano())
		go2leanSystems[sys]()
		if go2leanrand.IntN(4) == 0 {
			// The other goroutines can run after the end of main.
			go2leantime.Sleep(200 * go2leantime.Microsecond)
		}
		go2leanfmt.Println("OK")
	}
	go2leantime.Sleep(go2leantime.Millisecond)
	go2leanos.Exit(0)
}

`

// sysCompare runs one system in Go and compares its outcomes with the model.
type sysCompare struct {
	sys   translate.SystemRun
	index int
	model sysModel
	rep   *SystemReport
	seen  map[string]bool
	told  map[string]bool // the mismatches that the report has
	hangs int
	runs  int // with this binary
}

func (c *sysCompare) mismatch(goText string) {
	if first := strings.SplitN(goText, "\n", 2)[0]; !c.told[first] {
		c.told[first] = true
		c.rep.Mismatches = append(c.rep.Mismatches, Mismatch{Call: c.sys.Name + "()", Go: goText, Lean: c.model.names()})
	}
}

// outcome records an outcome of a run in Go. detail is the output of Go.
func (c *sysCompare) outcome(o, detail string) {
	c.seen[o] = true
	if c.model.excludes(o) {
		c.mismatch(strings.TrimSpace(o + "\n" + detail))
	}
}

func (c *sysCompare) finish() {
	for o := range c.seen {
		c.rep.Seen = append(c.rep.Seen, o)
	}
	for o := range c.model.has {
		seen := c.seen[o]
		switch o {
		case sysWGRace:
			// Go has a panic, or the race detector a report.
			seen = c.seen[sysPanic] || c.seen[sysRace]
		case sysForever, sysDeadlock:
			seen = seen || c.seen[sysHang]
		}
		if !seen {
			c.rep.Unseen = append(c.rep.Unseen, o)
		}
	}
	sort.Strings(c.rep.Seen)
	sort.Strings(c.rep.Unseen)
}

// The limits of the runs of one system with one binary.
const (
	sysProcesses = 24 // a process ends at a panic, a deadlock or a race
	sysChunk     = 50 // runs in one process
	sysHangs     = 3  // processes that end at a hang
	// sysLimit is the time after which no new run starts: the runs of a
	// program with long loops could take hours.
	sysLimit = time.Minute
	sysWait  = time.Second
	// sysDeadWait is sysWait for a program that can have a deadlock, and no
	// goroutine that runs forever, without the race detector: Go reports the
	// deadlock, so only a slow machine needs the time. It is also for a program
	// with a data race that has neither in the model.
	sysDeadWait = 15 * time.Second
	// sysLongWait is the time after which a run that must end is a hang. It
	// is long, because a machine with much work can stop a process.
	sysLongWait = 90 * time.Second
)

func (c *sysCompare) run(bin, dir string, runs int, race bool) error {
	chunk := sysChunk
	if c.model.has[sysForever] {
		// A goroutine that a run leaves behind could run forever, and hide a
		// deadlock of a later run.
		chunk = 1
	}
	wait := sysLongWait
	switch {
	case c.model.excludes(sysHang):
	case c.model.has[sysForever], race && c.model.has[sysDeadlock]:
		wait = sysWait
	default:
		wait = sysDeadWait
	}
	procs := []int{1, 2, 4, 8}
	c.hangs, c.runs = 0, 0
	start := time.Now()
	for p := 0; p < sysProcesses && runs > 0; p++ {
		left := sysLimit - time.Since(start)
		if left <= 0 {
			break
		}
		if c.hangs == sysHangs || (c.hangs > 0 && c.model.excludes(sysHang)) {
			// Go does not find a deadlock in a program with the race
			// detector, so each one costs the time of a hang.
			break
		}
		n, err := c.process(bin, dir, min(chunk, runs), procs[p%len(procs)], wait, left)
		if err != nil {
			return err
		}
		runs -= n
		c.runs += n
		c.rep.Runs += n
		if race {
			c.rep.Race += n
		}
	}
	return nil
}

// process runs the system in one process, at most runs times, and gives the
// number of runs.
func (c *sysCompare) process(bin, dir string, runs, procs int, wait, limit time.Duration) (int, error) {
	cmd := exec.Command(bin, "-test.run=^TestGo2LeanSystem$", "-test.timeout=0")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "GO2LEAN_SYSTEM="+strconv.Itoa(c.index), "GO2LEAN_RUNS="+strconv.Itoa(runs), "GO2LEAN_BEFORE="+strconv.Itoa(c.runs),
		"GOMAXPROCS="+strconv.Itoa(procs), "GO2LEAN_LIMIT="+limit.String(),
		// The race detector sleeps for a second at the end of a process, which
		// looks like a hang.
		"GORACE=halt_on_error=1 atexit_sleep_ms=0", "GOTRACEBACK=single")
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		return 0, err
	}
	if err := cmd.Start(); err != nil {
		return 0, err
	}
	lines := make(chan string)
	go func() {
		sc := bufio.NewScanner(stdout)
		sc.Buffer(nil, 1<<24)
		for sc.Scan() {
			lines <- sc.Text()
		}
		close(lines)
	}()
	n, ends := 0, 0
	timer := time.NewTimer(sysLongWait) // for the start of the process
	defer timer.Stop()
	hung := false
	for open := true; open; {
		select {
		case line, ok := <-lines:
			if !ok {
				open = false
				break
			}
			timer.Reset(wait)
			switch f := strings.Fields(line); {
			case len(f) == 1 && f[0] == "RUN":
				n++
			case len(f) == 1 && f[0] == "OK":
				ends++
				c.outcome(sysEnd, "")
			case len(f) >= 2 && f[0] == "END":
				c.end(f[1], f[2:])
			}
		case <-timer.C:
			hung = true
			_ = cmd.Process.Kill()
			for range lines {
			}
			open = false
		}
	}
	werr := cmd.Wait()
	if hung {
		if n == 0 {
			return 0, fmt.Errorf("the system %s did not start", c.sys.Name)
		}
		c.hangs++
		c.outcome(sysHang, fmt.Sprintf("no end, no panic and no deadlock after %v", wait))
		return n, nil
	}
	if werr == nil {
		if n == 0 || ends < n {
			// Something other than the test ended the process: this is no run.
			return 0, fmt.Errorf("the system %s did not run: the test program of the package ended with no error before the end of the system (a TestMain must call m.Run)", c.sys.Name)
		}
		return n, nil
	}
	var ee *exec.ExitError
	text := stderr.String()
	if n == 0 || !errors.As(werr, &ee) {
		return 0, fmt.Errorf("the system %s: %v\n%s", c.sys.Name, werr, text)
	}
	o := crash(text)
	if o == "" {
		return 0, fmt.Errorf("the system %s: %v\n%s", c.sys.Name, werr, text)
	}
	c.outcome(o, firstLines(text, 30))
	return n, nil
}

// crash gives the outcome of a process that ended with an error.
func crash(stderr string) string {
	switch {
	case strings.Contains(stderr, "WARNING: DATA RACE"), strings.Contains(stderr, "fatal error: concurrent map"):
		return sysRace
	case strings.Contains(stderr, "all goroutines are asleep - deadlock!"):
		return sysDeadlock
	case strings.Contains(stderr, "fatal error: sync: "), strings.HasPrefix(stderr, "panic: "), strings.Contains(stderr, "\npanic: "):
		return sysPanic
	}
	return ""
}

func firstLines(s string, n int) string {
	lines := strings.Split(strings.TrimSpace(s), "\n")
	return strings.Join(lines[:min(n, len(lines))], "\n")
}

// end compares the variables of main at its end.
func (c *sysCompare) end(which string, vals []string) {
	k, err := strconv.Atoi(which)
	if err != nil || k >= len(c.sys.Ends) || len(vals) != len(c.sys.Ends[k].Vars) {
		c.mismatch("the end " + which + " " + strings.Join(vals, " ") + " that the test does not know")
		return
	}
	var vars []translate.SystemVar
	var known, text []string
	for i, v := range c.sys.Ends[k].Vars {
		if vals[i] != "-" {
			vars, known = append(vars, v), append(known, vals[i])
			text = append(text, v.Name+" = "+vals[i])
		}
	}
	if what, ok := c.model.endOK(vars, known); !ok {
		c.mismatch(fmt.Sprintf("an end with %s (the model has no end with this value of %s)", strings.Join(text, ", "), what))
	}
}

// SystemsDiffer says that a concurrent program has an outcome in Go that its
// model does not have.
func (r *Report) SystemsDiffer() bool {
	return slices.ContainsFunc(r.Systems, func(s SystemReport) bool { return len(s.Mismatches) > 0 })
}
