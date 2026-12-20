package diff

import (
	"bufio"
	"fmt"
	"io"
	"os"
	"sort"
	"strconv"
	"strings"
)

// The coverage table of issue #441 (part of #189): for each model of the
// library, how many calls reached it, and how many of them compared a result
// with Go exactly, reached an opaque value (unknown, not compared), or
// differed. It is a TSV so that the corpus runners can write one for each
// program, merge them, and compare the sum with a checked-in baseline.
//
//	# comment
//	model<TAB>reached<TAB>compared<TAB>unknown<TAB>differed
//
// An unknown call is never added to compared.

// CoverageTable is a coverage for each model.
type CoverageTable map[string]*Coverage

// Table gives the coverage of the report.
func (r *Report) Table() CoverageTable {
	t := CoverageTable{}
	for m, c := range r.Coverage {
		cc := *c
		t[m] = &cc
	}
	return t
}

// Add adds the counts of u to t.
func (t CoverageTable) Add(u CoverageTable) {
	for m, c := range u {
		d := t[m]
		if d == nil {
			d = &Coverage{}
			t[m] = d
		}
		d.Reached += c.Reached
		d.Compared += c.Compared
		d.Unknown += c.Unknown
		d.Differed += c.Differed
	}
}

// Names gives the models, sorted.
func (t CoverageTable) Names() []string {
	var names []string
	for m := range t {
		names = append(names, m)
	}
	sort.Strings(names)
	return names
}

// WriteTSV writes the table, after the lines of comment.
func (t CoverageTable) WriteTSV(w io.Writer, comment string) error {
	bw := bufio.NewWriter(w)
	for _, l := range strings.Split(strings.TrimSpace(comment), "\n") {
		if l != "" {
			fmt.Fprintf(bw, "# %s\n", l)
		}
	}
	for _, m := range t.Names() {
		c := t[m]
		fmt.Fprintf(bw, "%s\t%d\t%d\t%d\t%d\n", m, c.Reached, c.Compared, c.Unknown, c.Differed)
	}
	return bw.Flush()
}

// ParseCoverageTSV reads a table.
func ParseCoverageTSV(r io.Reader) (CoverageTable, error) {
	t := CoverageTable{}
	sc := bufio.NewScanner(r)
	n := 0
	for sc.Scan() {
		n++
		l := strings.TrimSpace(sc.Text())
		if l == "" || strings.HasPrefix(l, "#") {
			continue
		}
		f := strings.Split(l, "\t")
		if len(f) != 5 {
			return nil, fmt.Errorf("line %d: want model, reached, compared, unknown, differed separated by tabs", n)
		}
		var v [4]int
		for i := range v {
			x, err := strconv.Atoi(f[i+1])
			if err != nil || x < 0 {
				return nil, fmt.Errorf("line %d: %q is not a count", n, f[i+1])
			}
			v[i] = x
		}
		if v[1]+v[2]+v[3] > v[0] {
			return nil, fmt.Errorf("line %d: %s: compared + unknown + differed exceeds reached", n, f[0])
		}
		c := &Coverage{Reached: v[0], Compared: v[1], Unknown: v[2], Differed: v[3]}
		if d := t[f[0]]; d != nil {
			// The same model twice in one file: add.
			t.Add(CoverageTable{f[0]: c})
		} else {
			t[f[0]] = c
		}
	}
	return t, sc.Err()
}

// ReadCoverageTSV reads the files and adds their tables.
func ReadCoverageTSV(files ...string) (CoverageTable, error) {
	t := CoverageTable{}
	for _, f := range files {
		fh, err := os.Open(f)
		if err != nil {
			return nil, err
		}
		u, err := ParseCoverageTSV(fh)
		fh.Close()
		if err != nil {
			return nil, fmt.Errorf("%s: %v", f, err)
		}
		t.Add(u)
	}
	return t, nil
}

// Regressions compares the coverage now with the baseline, and gives one
// line for each loss:
//
//   - a model with a compared call in the baseline has fewer compared calls now
//     (a model that was exact became opaque, or a program that reached it is
//     not translated or does not compare any more); a model that is missing
//     now counts, unless partial is set (a run of one package);
//   - a model has a differing call now and had none in the baseline.
//
// More compared calls, and models that are new, are not losses: Improvements
// says them, and the baseline is updated on purpose.
func (t CoverageTable) Regressions(baseline CoverageTable, partial bool) []string {
	var bad []string
	for _, m := range baseline.Names() {
		b := baseline[m]
		c, ok := t[m]
		switch {
		case !ok && partial:
		case !ok:
			if b.Compared > 0 {
				bad = append(bad, fmt.Sprintf("%s: %d compared calls in the baseline, and no call reaches it now", m, b.Compared))
			}
		case c.Compared < b.Compared:
			bad = append(bad, fmt.Sprintf("%s: compared calls %d -> %d (reached %d -> %d, unknown %d -> %d)", m, b.Compared, c.Compared, b.Reached, c.Reached, b.Unknown, c.Unknown))
		}
	}
	for _, m := range t.Names() {
		if c := t[m]; c.Differed > 0 && (baseline[m] == nil || baseline[m].Differed == 0) {
			bad = append(bad, fmt.Sprintf("%s: %d calls differ from Go", m, c.Differed))
		}
	}
	return bad
}

// Improvements gives the models that compare more calls than the baseline, or
// that the baseline does not know: the lines to commit with -write.
func (t CoverageTable) Improvements(baseline CoverageTable) []string {
	var out []string
	for _, m := range t.Names() {
		c, b := t[m], baseline[m]
		switch {
		case b == nil:
			out = append(out, fmt.Sprintf("%s: new (compared %d of %d)", m, c.Compared, c.Reached))
		case c.Compared > b.Compared:
			out = append(out, fmt.Sprintf("%s: compared calls %d -> %d", m, b.Compared, c.Compared))
		}
	}
	return out
}

// Print writes the table, and says which models have no compared call.
func (t CoverageTable) Print(w io.Writer) {
	fmt.Fprintf(w, "coverage of %d models of the library: calls that reached it, compared with Go, unknown, different\n", len(t))
	var none int
	for _, m := range t.Names() {
		c := t[m]
		note := ""
		if c.Compared == 0 {
			note = "  <- no compared call: trusted without a check"
			none++
		}
		fmt.Fprintf(w, "  %-34s %6d %6d %6d %4d%s\n", m, c.Reached, c.Compared, c.Unknown, c.Differed, note)
	}
	fmt.Fprintf(w, "%d of %d models have no compared call\n", none, len(t))
}
