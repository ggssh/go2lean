// Command stdinventory measures recorded mappings of public Go standard-library
// declarations to Lean models. See USAGE.md for the denominators and limits.
package main

import (
	"bytes"
	"encoding/csv"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"runtime"
	"sort"

	"github.com/kitproj/go2lean/internal/libstatus"
)

var status = libstatus.TSV

type row struct {
	Package, Name, Kind                string
	Status, Fidelity, Model, Reason    string
	Corpus, Survey                     int
	CorpusRestricted, SurveyRestricted int
}

type counts struct {
	Total, Translated, Modelled, Havoc, Rejected, NotYet, Exact int
	Corpus, CorpusMapped, CorpusRestricted, CorpusExact         int
	Survey, SurveyMapped, SurveyRestricted, SurveyExact         int
	Assumption, Unreviewed                                      int
}

func (c *counts) add(r *row) {
	c.Total++
	c.Corpus += r.Corpus
	c.Survey += r.Survey
	switch r.Status {
	case "translated":
		c.Translated++
	case "modelled":
		c.Modelled++
	case "havoc":
		c.Havoc++
	case "rejected":
		c.Rejected++
		return
	case "not yet":
		c.NotYet++
		return
	}
	switch r.Fidelity {
	case "exact":
		c.Exact++
		c.CorpusExact += r.Corpus - r.CorpusRestricted
		c.SurveyExact += r.Survey - r.SurveyRestricted
	case "assumption":
		c.Assumption++
	case "unreviewed":
		c.Unreviewed++
	}
	c.CorpusRestricted += r.CorpusRestricted
	c.SurveyRestricted += r.SurveyRestricted
	c.CorpusMapped += r.Corpus
	c.SurveyMapped += r.Survey
}

type report struct {
	Version, Target string
	Corpus, Survey  []string
	Packages        map[string]*counts
	Total           counts
	Rows            []*row `json:",omitempty"`
}

func summarize(rows map[string]*row, details bool) report {
	r := report{Version: runtime.Version(), Target: "linux/amd64 CGO_ENABLED=0", Packages: map[string]*counts{}}
	for _, d := range rows {
		if r.Packages[d.Package] == nil {
			r.Packages[d.Package] = new(counts)
		}
		r.Packages[d.Package].add(d)
		r.Total.add(d)
		if details {
			r.Rows = append(r.Rows, d)
		}
	}
	sort.Slice(r.Rows, func(i, j int) bool {
		a, b := r.Rows[i], r.Rows[j]
		if x, y := a.Corpus+a.Survey, b.Corpus+b.Survey; x != y {
			return x > y
		}
		if a.Package != b.Package {
			return a.Package < b.Package
		}
		return a.Name < b.Name
	})
	return r
}

func apply(rows map[string]*row, data []byte) error {
	reader := csv.NewReader(bytes.NewReader(data))
	reader.Comma = '\t'
	reader.Comment = '#'
	reader.FieldsPerRecord = 5
	for {
		fields, err := reader.Read()
		if errors.Is(err, io.EOF) {
			return nil
		}
		if err != nil {
			return err
		}
		key, kind, fidelity, model, why := fields[0], fields[1], fields[2], fields[3], fields[4]
		d := rows[key]
		if d == nil {
			return fmt.Errorf("missing declaration %s on %s", key, runtime.Version())
		}
		if d.Status != "not yet" || d.Reason != "" {
			return fmt.Errorf("duplicate %s", key)
		}
		switch kind {
		case "translated", "modelled", "not yet":
			switch fidelity {
			case "exact", "assumption", "unreviewed":
			default:
				return fmt.Errorf("invalid fidelity for %s", key)
			}
		case "havoc", "rejected":
			if fidelity != kind {
				return fmt.Errorf("invalid fidelity for %s", key)
			}
		default:
			return fmt.Errorf("invalid status for %s", key)
		}
		if (kind == "rejected") != (model == "") || why == "" {
			return fmt.Errorf("missing or inconsistent evidence for %s", key)
		}
		d.Status, d.Fidelity, d.Model, d.Reason = kind, fidelity, model, why
	}
}

func (r report) write(w io.Writer) {
	fmt.Fprintf(w, "# %s %s corpus=%q survey=%q\n", r.Version, r.Target, r.Corpus, r.Survey)
	if len(r.Rows) > 0 {
		fmt.Fprintln(w, "package\tname\tkind\tstatus\tfidelity\tmodel\tcorpus\tsurvey\tcorpus restricted\tsurvey restricted\treason")
		for _, d := range r.Rows {
			fmt.Fprintf(w, "%s\t%s\t%s\t%s\t%s\t%s\t%d\t%d\t%d\t%d\t%s\n", d.Package, d.Name, d.Kind, d.Status, d.Fidelity, d.Model, d.Corpus, d.Survey, d.CorpusRestricted, d.SurveyRestricted, d.Reason)
		}
	}
	fmt.Fprintln(w, "package\ttotal\ttranslated\tmodelled\thavoc\trejected\tnot yet\texact\tassumption\tunreviewed\tmapped\tcorpus mapped\tcorpus restricted\tcorpus exact\tsurvey mapped\tsurvey restricted\tsurvey exact")
	printCounts := func(name string, c *counts) {
		fmt.Fprintf(w, "%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%s\t%s\t%d\t%s\t%s\t%d\t%s\n",
			name, c.Total, c.Translated, c.Modelled, c.Havoc, c.Rejected, c.NotYet, c.Exact, c.Assumption, c.Unreviewed,
			ratio(c.Translated+c.Modelled+c.Havoc, c.Total),
			ratio(c.CorpusMapped, c.Corpus), c.CorpusRestricted, ratio(c.CorpusExact, c.Corpus),
			ratio(c.SurveyMapped, c.Survey), c.SurveyRestricted, ratio(c.SurveyExact, c.Survey))
	}
	var names []string
	for k := range r.Packages {
		names = append(names, k)
	}
	sort.Strings(names)
	for _, k := range names {
		printCounts(k, r.Packages[k])
	}
	printCounts("TOTAL", &r.Total)
}

func ratio(n, d int) string {
	if d == 0 {
		return "n/a"
	}
	return fmt.Sprintf("%d/%d (%d.%02d%%)", n, d, n*100/d, n*10000/d%100)
}

func run() error {
	version := flag.String("version", "go1.24.11", "required Go toolchain version, or current to use the local toolchain")
	summary := flag.Bool("summary", false, "omit individual declarations")
	asJSON := flag.Bool("json", false, "emit JSON")
	var corpus, survey []string
	flag.Func("corpus", "corpus module source directory (repeatable)", func(s string) error { corpus = append(corpus, s); return nil })
	flag.Func("survey", "survey module source directory (repeatable)", func(s string) error { survey = append(survey, s); return nil })
	flag.Parse()
	if *version != "current" && *version != runtime.Version() {
		return fmt.Errorf("need %s, built with %s. Run GOTOOLCHAIN=%s go run ./cmd/stdinventory or pass -version=current", *version, runtime.Version(), *version)
	}
	if flag.NArg() != 0 {
		return fmt.Errorf("unexpected argument %s", flag.Arg(0))
	}
	rows, err := inventory()
	if err != nil {
		return err
	}
	if err := apply(rows, status); err != nil {
		return err
	}
	for i, dirs := range [][]string{corpus, survey} {
		for _, dir := range dirs {
			if err := calls(dir, rows, i == 1); err != nil {
				return err
			}
		}
	}
	r := summarize(rows, !*summary)
	r.Corpus, r.Survey = corpus, survey
	if *asJSON {
		return json.NewEncoder(os.Stdout).Encode(r)
	}
	r.write(os.Stdout)
	return nil
}

func main() {
	if err := run(); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
