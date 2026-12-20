package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"sort"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

// maxPositions is the number of positions that the text output shows for
// each function or construct. The JSON output has all of them.
const maxPositions = 5

// needsReport is the output of go2lean needs.
type needsReport struct {
	// Models are the library functions, types and variables with no model,
	// the most uses first.
	Models []need `json:"models"`
	// OtherModules are the functions, types and variables of packages of
	// other modules, which go2lean does not translate (issue #78).
	OtherModules []need `json:"otherModules"`
	// Unsupported are the constructs that go2lean does not support yet.
	Unsupported []need `json:"unsupported"`
	// SharedMemory are the unsupported constructs that share memory, by
	// the rule of docs/design/shared-memory.md that would accept them.
	SharedMemory []sharedRule `json:"sharedMemory"`
	// Other are the other translation errors (for example, in a contract).
	Other []otherError `json:"other"`
	// Packages are the packages that go2lean could not read.
	Packages []packageError `json:"packages"`
	// Functions is, with -all, the share of the functions of each package
	// that translate (issues #360, #369).
	Functions []packageFuncs `json:"functions,omitempty"`
}

// packageFuncs counts the functions and methods with a body in a package.
type packageFuncs struct {
	Dir string `json:"dir"`
	// Total is the number of functions. Translate has no blocker and no
	// //lean:trusted; Trusted have //lean:trusted and no blocker; Blocked
	// have a blocker. They add up to Total.
	Total        int           `json:"total"`
	Translate    int           `json:"translate"`
	Trusted      int           `json:"trusted"`
	Blocked      int           `json:"blocked"`
	BlockedFuncs []blockedFunc `json:"blockedFunctions"`
}

// blockedFunc is a function that does not translate, with its first reason.
type blockedFunc struct {
	Name     string `json:"name"`
	Position string `json:"position"`
	// Reason is the first unsupported construct or missing model in the
	// function, and Count the number of its blockers.
	Reason string `json:"reason"`
	Count  int    `json:"count"`
}

type need struct {
	Name        string `json:"name"`
	Count       int    `json:"count"`
	Issue       int    `json:"issue,omitempty"`
	IssueURL    string `json:"issueURL,omitempty"`
	SearchURL   string `json:"searchURL,omitempty"`
	NewIssueURL string `json:"newIssueURL,omitempty"`
	// Rules counts the uses of a construct that shares memory by the rule
	// that would accept them.
	Rules map[string]int `json:"rules,omitempty"`
	// Cascade counts the names that the construct leaves with no value in
	// its function (`the name ok`): they are not counted as places.
	Cascade   int      `json:"cascade,omitempty"`
	Positions []string `json:"positions"`
}

// sharedRule is a rule of the design for shared memory, with the uses that
// it would accept.
type sharedRule struct {
	Rule string `json:"rule"`
	Text string `json:"text"`
	// Count is the number of uses.
	Count int `json:"count"`
	// Reasons counts the uses by the construct (the name in Unsupported).
	Reasons   []reasonCount `json:"reasons"`
	Positions []string      `json:"positions"`
}

type reasonCount struct {
	Name  string `json:"name"`
	Count int    `json:"count"`
}

type otherError struct {
	Position string `json:"position"`
	Message  string `json:"message"`
}

type packageError struct {
	Dir   string `json:"dir"`
	Error string `json:"error"`
}

// needs lists the library calls that have no model and the unsupported
// constructs in the packages in dirs. It does not stop at the first error.
// It returns false if a package could not be read.
func needs(dirs []string, opts translate.Options, asJSON bool, stdout io.Writer) bool {
	rep := needsReport{Models: []need{}, OtherModules: []need{}, Unsupported: []need{}, SharedMemory: []sharedRule{}, Other: []otherError{}, Packages: []packageError{}}
	models := map[string]*need{}
	others := map[string]*need{}
	unsupported := map[string]*need{}
	add := func(m map[string]*need, e *translate.Error, pos string) {
		n := m[e.Name]
		if n == nil {
			n = &need{Name: e.Name, Issue: e.Issue}
			m[e.Name] = n
		}
		n.Count++
		n.Positions = append(n.Positions, pos)
		if e.Rule != "" {
			if n.Rules == nil {
				n.Rules = map[string]int{}
			}
			n.Rules[e.Rule]++
		}
	}
	rules := map[string]*sharedRule{}
	reasons := map[string]map[string]int{}
	for _, dir := range dirs {
		res, err := translate.NeedsPackage(dir, opts)
		if err != nil {
			rep.Packages = append(rep.Packages, packageError{Dir: dir, Error: err.Error()})
			if errors.Is(err, translate.ErrNewerGo) {
				// Every package would give this error.
				break
			}
			continue
		}
		if opts.All {
			rep.Functions = append(rep.Functions, funcShare(dir, res.Funcs))
		}
		for _, e := range res.Errors {
			if e.Cause != nil {
				// The name has no value because of the cause: count it there.
				if n := causeNeed(e.Cause, models, others, unsupported); n != nil {
					n.Cascade++
					continue
				}
			}
			pos := fmt.Sprintf("%s:%d:%d", e.Pos.Filename, e.Pos.Line, e.Pos.Column)
			switch e.Kind {
			case translate.NoModel:
				add(models, e, pos)
			case translate.OtherModule:
				add(others, e, pos)
			case translate.Unsupported:
				add(unsupported, e, pos)
				if e.Rule != "" {
					r := rules[e.Rule]
					if r == nil {
						r = &sharedRule{Rule: e.Rule}
						rules[e.Rule] = r
						reasons[e.Rule] = map[string]int{}
					}
					r.Count++
					r.Positions = append(r.Positions, pos)
					reasons[e.Rule][e.Name]++
				}
			default:
				msg, _, _ := strings.Cut(e.Msg, "\n")
				rep.Other = append(rep.Other, otherError{Position: pos, Message: msg})
			}
		}
	}
	rep.Models = sortNeeds(models, true)
	rep.OtherModules = sortNeeds(others, false)
	rep.Unsupported = sortNeeds(unsupported, false)
	for _, r := range translate.Rules {
		if sr := rules[r.Key]; sr != nil {
			sr.Text = r.Text
			for name, n := range reasons[r.Key] {
				sr.Reasons = append(sr.Reasons, reasonCount{name, n})
			}
			sort.Slice(sr.Reasons, func(i, j int) bool {
				a, b := sr.Reasons[i], sr.Reasons[j]
				if a.Count != b.Count {
					return a.Count > b.Count
				}
				return a.Name < b.Name
			})
			rep.SharedMemory = append(rep.SharedMemory, *sr)
		}
	}
	if asJSON {
		enc := json.NewEncoder(stdout)
		enc.SetIndent("", "  ")
		enc.SetEscapeHTML(false)
		enc.Encode(rep)
	} else {
		printNeeds(stdout, rep)
	}
	return len(rep.Packages) == 0
}

// shorten cuts a long reason at the first ": " or " (", or at 100
// characters; the JSON output has the whole text.
func shorten(s string) string {
	for _, sep := range []string{": ", " ("} {
		if i := strings.Index(s, sep); i > 0 {
			s = s[:i]
		}
	}
	if r := []rune(s); len(r) > 100 {
		s = string(r[:100]) + "…"
	}
	return s
}

// funcShare counts the functions of a package by what stops them.
func funcShare(dir string, funcs []translate.FuncStatus) packageFuncs {
	pf := packageFuncs{Dir: dir, Total: len(funcs), BlockedFuncs: []blockedFunc{}}
	for _, f := range funcs {
		switch {
		case len(f.Blockers) > 0:
			b := f.Blockers[0]
			pf.Blocked++
			pf.BlockedFuncs = append(pf.BlockedFuncs, blockedFunc{Name: f.Name,
				Position: fmt.Sprintf("%s:%d:%d", f.Pos.Filename, f.Pos.Line, f.Pos.Column),
				Reason:   b.Name, Count: len(f.Blockers)})
			if b.Name == "" {
				pf.BlockedFuncs[len(pf.BlockedFuncs)-1].Reason, _, _ = strings.Cut(b.Msg, "\n")
			}
		case f.Trusted:
			pf.Trusted++
		default:
			pf.Translate++
		}
	}
	return pf
}

// causeNeed gives the need that counts the error cause, or nil if the error
// is not one of those lists (an other error).
func causeNeed(cause *translate.Error, models, others, unsupported map[string]*need) *need {
	switch cause.Kind {
	case translate.NoModel:
		return models[cause.Name]
	case translate.OtherModule:
		return others[cause.Name]
	case translate.Unsupported:
		return unsupported[cause.Name]
	}
	return nil
}

// sortNeeds gives the needs with the most uses first, and fills in the
// issue links. For a library function with no issue, the links search for
// an issue and open one.
func sortNeeds(m map[string]*need, model bool) []need {
	out := []need{}
	for _, n := range m {
		if n.Issue != 0 {
			n.IssueURL = translate.IssueURL(n.Issue)
		} else if model {
			n.SearchURL = translate.SearchURL(n.Name)
			n.NewIssueURL = translate.NewIssueURL(n.Name)
		}
		out = append(out, *n)
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i].Count != out[j].Count {
			return out[i].Count > out[j].Count
		}
		return out[i].Name < out[j].Name
	})
	return out
}

// ruleList gives the counts of a need by rule, in the order of the design:
// "alias 3, move 1".
func ruleList(m map[string]int) string {
	var parts []string
	for _, r := range translate.Rules {
		if n := m[r.Key]; n > 0 {
			parts = append(parts, fmt.Sprintf("%s %d", r.Key, n))
		}
	}
	return strings.Join(parts, ", ")
}

// positions gives the first positions, and the number of the others.
func positions(pos []string) string {
	more := ""
	if len(pos) > maxPositions {
		more = fmt.Sprintf(" and %d more", len(pos)-maxPositions)
		pos = pos[:maxPositions]
	}
	return strings.Join(pos, ", ") + more
}

func printNeeds(w io.Writer, rep needsReport) {
	section := func(title string, ns []need) {
		calls := 0
		for _, n := range ns {
			calls += n.Count
		}
		fmt.Fprintf(w, "%s: %d, at %d places\n", title, len(ns), calls)
		for _, n := range ns {
			fmt.Fprintf(w, "\n%5d  %s\n", n.Count, n.Name)
			switch {
			case n.IssueURL != "":
				fmt.Fprintf(w, "       issue: %s\n", n.IssueURL)
			case n.SearchURL != "":
				fmt.Fprintf(w, "       no issue: search %s or open %s\n", n.SearchURL, n.NewIssueURL)
			}
			if len(n.Rules) > 0 {
				fmt.Fprintf(w, "       shared memory, by rule: %s\n", ruleList(n.Rules))
			}
			if n.Cascade > 0 {
				fmt.Fprintf(w, "       and %d uses of the names it sets, not counted\n", n.Cascade)
			}
			fmt.Fprintf(w, "       at: %s\n", positions(n.Positions))
		}
	}
	section("Library code with no model", rep.Models)
	if len(rep.OtherModules) > 0 {
		fmt.Fprintln(w)
		section("Code from other modules, which go2lean does not translate", rep.OtherModules)
	}
	fmt.Fprintln(w)
	section("Unsupported constructs", rep.Unsupported)
	if len(rep.SharedMemory) > 0 {
		uses := 0
		for _, r := range rep.SharedMemory {
			uses += r.Count
		}
		fmt.Fprintf(w, "\nShared memory, by the rule of docs/design/shared-memory.md that would accept the use: %d places\n", uses)
		for _, r := range rep.SharedMemory {
			fmt.Fprintf(w, "\n%5d  %s: %s\n", r.Count, r.Rule, r.Text)
			for _, c := range r.Reasons {
				fmt.Fprintf(w, "%11d  %s\n", c.Count, c.Name)
			}
			fmt.Fprintf(w, "       at: %s\n", positions(r.Positions))
		}
	}
	if len(rep.Functions) > 0 {
		fmt.Fprintf(w, "\nFunctions that translate, by package:\n")
		var all packageFuncs
		for _, p := range rep.Functions {
			all.Total, all.Translate, all.Trusted, all.Blocked = all.Total+p.Total, all.Translate+p.Translate, all.Trusted+p.Trusted, all.Blocked+p.Blocked
			if p.Total == 0 {
				continue
			}
			fmt.Fprintf(w, "\n%s: %d functions: %d translate, %d //lean:trusted, %d blocked\n", p.Dir, p.Total, p.Translate, p.Trusted, p.Blocked)
			for _, b := range p.BlockedFuncs {
				more := ""
				if b.Count > 1 {
					more = fmt.Sprintf(" (and %d more)", b.Count-1)
				}
				fmt.Fprintf(w, "    %s (%s): %s%s\n", b.Name, b.Position, shorten(b.Reason), more)
			}
		}
		fmt.Fprintf(w, "\nAll packages: %d functions: %d translate, %d //lean:trusted, %d blocked\n", all.Total, all.Translate, all.Trusted, all.Blocked)
	}
	if len(rep.Other) > 0 {
		fmt.Fprintf(w, "\nOther errors: %d\n\n", len(rep.Other))
		for _, o := range rep.Other {
			fmt.Fprintf(w, "%s: %s\n", o.Position, o.Message)
		}
	}
	if len(rep.Packages) > 0 {
		fmt.Fprintf(w, "\nPackages that go2lean could not read: %d\n\n", len(rep.Packages))
		for _, p := range rep.Packages {
			fmt.Fprintf(w, "%s: %s\n", p.Dir, p.Error)
		}
	}
}
