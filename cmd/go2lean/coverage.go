package main

import (
	"fmt"
	"io"
	"os"

	"github.com/kitproj/go2lean/internal/diff"
)

// coverageCmd adds the per-model coverage files that run-diff wrote with
// -coverage-tsv (one for each program of a corpus), prints the sum, and
// compares it with a checked-in baseline (issue #441). It exits with 1 if a
// model that compared calls in the baseline compares fewer now, or if a model
// has a call that differs from Go and the baseline has none.
func coverageCmd(args []string, stdout, stderr io.Writer) int {
	fs := flags(stderr)
	baseline := fs.String("baseline", "", "a coverage TSV that the sum must not fall below")
	write := fs.String("write", "", "write the sum to this file (the new baseline, after a deliberate change)")
	comment := fs.String("comment", "go2lean coverage -write", "the comment at the top of the file of -write")
	partial := fs.Bool("partial", false, "the run did not reach every model of the baseline (one package): do not count a missing model as lost")
	quiet := fs.Bool("q", false, "do not print the table")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if fs.NArg() == 0 {
		fmt.Fprintln(stderr, "go2lean coverage: no coverage file: run-diff -coverage-tsv writes them")
		return 2
	}
	sum, err := diff.ReadCoverageTSV(fs.Args()...)
	if err != nil {
		fmt.Fprintf(stderr, "go2lean coverage: %v\n", err)
		return 1
	}
	if !*quiet {
		sum.Print(stdout)
	}
	if *write != "" {
		f, err := os.Create(*write)
		if err == nil {
			err = sum.WriteTSV(f, *comment)
			if cerr := f.Close(); err == nil {
				err = cerr
			}
		}
		if err != nil {
			fmt.Fprintf(stderr, "go2lean coverage: %v\n", err)
			return 1
		}
	}
	if *baseline == "" {
		return 0
	}
	base, err := diff.ReadCoverageTSV(*baseline)
	if err != nil {
		fmt.Fprintf(stderr, "go2lean coverage: %v\n", err)
		return 1
	}
	for _, l := range sum.Improvements(base) {
		fmt.Fprintf(stdout, "coverage improved: %s (commit the new baseline: go2lean coverage -write %s ...)\n", l, *baseline)
	}
	bad := sum.Regressions(base, *partial)
	for _, l := range bad {
		fmt.Fprintf(stdout, "coverage lost: %s\n", l)
	}
	if len(bad) > 0 {
		fmt.Fprintf(stdout, "%d models lost coverage against %s\n", len(bad), *baseline)
		return 1
	}
	fmt.Fprintf(stdout, "coverage: no model lost compared calls against %s\n", *baseline)
	return 0
}
