package main

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/printer"
	"go/token"
	"io"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

// contracts.lock (issue #299, guardrail version 1): the contracts of a Go
// module, so that a change to a contract fails `go2lean check`. There is one
// lock file for each module, next to go.mod. It has one entry for each
// function with a contract:
//
//	func <package, from the module root> <name>
//		sig <signature>
//		<kind> <text of the line>      (one for each locked //lean: line)
//		body sha256:<hash>             (only for //lean:trusted)
//
// It keeps the text of the contract lines, not only a hash, so that version 2
// (#300) can compare the strength of two contracts with no new format.

const lockFile = "contracts.lock"

const lockHeader = `# contracts.lock: the //lean: contracts of this module, made by go2lean lock.
# go2lean check fails when a contract here is changed, removed, or made
# trusted or may_panic. Only a person runs go2lean lock again and commits the
# result; an agent must never re-lock its own change (docs/agents.md).
lock 1
`

// lockedKinds are the //lean: lines that are part of the promise of a
// function. invariant and decreases help the proof and are not locked: the
// proof is still checked.
var lockedKinds = map[string]bool{
	"requires": true, "ensures": true, "always": true,
	"may_panic": true, "trusted": true, "weak": true,
}

type lockEntry struct {
	pkg, name, sig string
	lines          []string // "kind text", the spaces normalized
	body           string   // the hash of the body of a //lean:trusted function
	pos            string   // where it is: the Go position, or the line of the lock file
}

// display is F for a function of the root package, and pkg.F otherwise.
func (e *lockEntry) display() string {
	if e.pkg == "." {
		return e.name
	}
	return e.pkg + "." + e.name
}

func (e *lockEntry) key() string { return e.pkg + " " + e.name }

func (e *lockEntry) has(kind string) bool {
	for _, l := range e.lines {
		if l == kind || strings.HasPrefix(l, kind+" ") {
			return true
		}
	}
	return false
}

// scanContracts reads the contracts of the functions of a package, without
// type-checking it.
func scanContracts(pkg *goPackage) ([]*lockEntry, error) {
	names, err := translate.GoFiles(pkg.Dir)
	if errors.Is(err, translate.ErrNoGoFiles) {
		return nil, nil
	}
	if err != nil {
		return nil, err
	}
	rel := relPath(pkg)
	if rel == "" {
		rel = "."
	}
	fset := token.NewFileSet()
	var out []*lockEntry
	for _, n := range names {
		f, err := parser.ParseFile(fset, n, nil, parser.ParseComments|parser.SkipObjectResolution)
		if err != nil {
			return nil, err
		}
		for _, d := range f.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Doc == nil {
				continue
			}
			e := &lockEntry{pkg: rel, name: funcName(fd), pos: displayPath(fset.Position(fd.Pos()).String())}
			for _, c := range fd.Doc.List {
				rest, ok := strings.CutPrefix(c.Text, "//lean:")
				if !ok {
					continue
				}
				kind, text, _ := strings.Cut(strings.Join(strings.Fields(rest), " "), " ")
				if lockedKinds[kind] {
					e.lines = append(e.lines, strings.TrimSpace(kind+" "+text))
				}
			}
			if len(e.lines) == 0 {
				continue
			}
			sigDecl := *fd
			sigDecl.Doc, sigDecl.Body = nil, nil
			e.sig = printNode(fset, &sigDecl)
			if e.has("trusted") && fd.Body != nil {
				sum := sha256.Sum256([]byte(printNode(fset, fd.Body)))
				e.body = "sha256:" + hex.EncodeToString(sum[:])
			}
			out = append(out, e)
		}
	}
	return out, nil
}

// printNode prints a node on one line, with the spaces normalized, so that
// formatting does not change it (comments are not a part of it).
func printNode(fset *token.FileSet, n ast.Node) string {
	var b bytes.Buffer
	cfg := printer.Config{Mode: printer.UseSpaces, Tabwidth: 8}
	if err := cfg.Fprint(&b, fset, n); err != nil {
		return err.Error()
	}
	if _, ok := n.(*ast.BlockStmt); ok {
		// Not collapsed: a string literal can hold spaces. Without the
		// positions, the printer lays the code out the same way each time.
		b.Reset()
		if err := cfg.Fprint(&b, token.NewFileSet(), n); err != nil {
			return err.Error()
		}
		return b.String()
	}
	return strings.Join(strings.Fields(b.String()), " ")
}

// funcName is F for a function and T.M for a method.
func funcName(fd *ast.FuncDecl) string {
	if fd.Recv == nil || len(fd.Recv.List) == 0 {
		return fd.Name.Name
	}
	t := fd.Recv.List[0].Type
	for {
		switch x := t.(type) {
		case *ast.StarExpr:
			t = x.X
			continue
		case *ast.ParenExpr:
			t = x.X
			continue
		case *ast.IndexExpr:
			t = x.X
			continue
		case *ast.IndexListExpr:
			t = x.X
			continue
		case *ast.Ident:
			return x.Name + "." + fd.Name.Name
		}
		return fd.Name.Name
	}
}

func formatLock(entries []*lockEntry) string {
	sort.Slice(entries, func(i, j int) bool { return entries[i].key() < entries[j].key() })
	var b strings.Builder
	b.WriteString(lockHeader)
	for _, e := range entries {
		fmt.Fprintf(&b, "\nfunc %s %s\n\tsig %s\n", e.pkg, e.name, e.sig)
		for _, l := range e.lines {
			fmt.Fprintf(&b, "\t%s\n", l)
		}
		if e.body != "" {
			fmt.Fprintf(&b, "\tbody %s\n", e.body)
		}
	}
	return b.String()
}

// readLock reads a lock file. The positions of its entries are "path:line".
func readLock(path string) ([]*lockEntry, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	var out []*lockEntry
	var cur *lockEntry
	sc := bufio.NewScanner(f)
	sc.Buffer(nil, 1<<20)
	versioned := false
	for n := 1; sc.Scan(); n++ {
		line := sc.Text()
		bad := func() error {
			return fmt.Errorf("%s:%d: not a line of a lock file: %q (run go2lean lock to make it again)", displayPath(path), n, line)
		}
		switch {
		case line == "" || strings.HasPrefix(line, "#"):
		case line == "lock 1":
			versioned = true
		case strings.HasPrefix(line, "lock "):
			return nil, fmt.Errorf("%s:%d: a lock file of a newer go2lean (%q)", displayPath(path), n, line)
		case strings.HasPrefix(line, "func "):
			parts := strings.Fields(line)
			if len(parts) != 3 {
				return nil, bad()
			}
			cur = &lockEntry{pkg: parts[1], name: parts[2], pos: fmt.Sprintf("%s:%d", displayPath(path), n)}
			out = append(out, cur)
		case strings.HasPrefix(line, "\t") && cur != nil:
			kind, text, _ := strings.Cut(line[1:], " ")
			switch {
			case kind == "sig":
				cur.sig = text
			case kind == "body":
				cur.body = text
			case lockedKinds[kind]:
				cur.lines = append(cur.lines, strings.TrimSpace(line))
			default:
				return nil, bad()
			}
		default:
			return nil, bad()
		}
	}
	if err := sc.Err(); err != nil {
		return nil, err
	}
	if !versioned {
		return nil, fmt.Errorf("%s: no \"lock 1\" line: it is not a lock file of go2lean (run go2lean lock to make it again)", displayPath(path))
	}
	return out, nil
}

// lockProblems compares the lock with the contracts in the code, for the
// functions of the packages that were scanned (and for the packages that are
// gone). fails are changes that fail the build; notes only report.
func lockProblems(lock, code []*lockEntry, scanned func(pkg string) bool) (fails, notes []string) {
	byKey := map[string]*lockEntry{}
	for _, e := range code {
		byKey[e.key()] = e
	}
	locked := map[string]bool{}
	for _, old := range lock {
		locked[old.key()] = true
		if !scanned(old.pkg) {
			continue
		}
		cur := byKey[old.key()]
		if cur == nil {
			fails = append(fails, fmt.Sprintf("%s: the contract of %s is removed (the function or its contract is gone)", old.pos, old.display()))
			continue
		}
		who := fmt.Sprintf("%s: %s", cur.pos, cur.display())
		var why []string
		for _, k := range []string{"trusted", "may_panic", "weak"} {
			if cur.has(k) && !old.has(k) {
				why = append(why, "it is now //lean:"+k)
			}
		}
		if cur.sig != old.sig {
			why = append(why, fmt.Sprintf("the signature changed from %q to %q", old.sig, cur.sig))
		}
		removed, added := multisetDiff(old.lines, cur.lines)
		for _, l := range removed {
			why = append(why, fmt.Sprintf("the line //lean:%s is gone or changed", l))
		}
		for _, l := range added {
			why = append(why, fmt.Sprintf("the line //lean:%s is new or changed", l))
		}
		if old.has("trusted") && cur.has("trusted") && old.body != cur.body {
			why = append(why, "the body of a //lean:trusted function changed: its proofs rest on it")
		}
		if len(why) > 0 {
			fails = append(fails, who+" differs from the lock: "+strings.Join(why, "; "))
		}
	}
	for _, e := range code {
		if !locked[e.key()] {
			notes = append(notes, fmt.Sprintf("%s: %s has a contract that %s does not have (it only adds a guarantee; go2lean lock adds it)", e.pos, e.display(), lockFile))
		}
	}
	sort.Strings(fails)
	sort.Strings(notes)
	return fails, notes
}

// multisetDiff gives the elements of a that b lacks, and of b that a lacks.
// The order of the lines does not matter.
func multisetDiff(a, b []string) (onlyA, onlyB []string) {
	count := map[string]int{}
	for _, s := range a {
		count[s]++
	}
	for _, s := range b {
		if count[s] > 0 {
			count[s]--
		} else {
			onlyB = append(onlyB, s)
		}
	}
	for _, s := range a {
		if count[s] > 0 {
			count[s]--
			onlyA = append(onlyA, s)
		}
	}
	return onlyA, onlyB
}

// moduleScan is the packages of one module, and their contracts.
type moduleScan struct {
	root    string
	pkgs    map[string]bool // the scanned packages, by path from the root
	entries []*lockEntry
}

// scanModules reads the contracts of the packages of the arguments (all the
// packages that a pattern gives, with or without contracts), by module.
func scanModules(args []string) ([]*moduleScan, error) {
	pkgs, err := goPackagesAll(args, true)
	if err != nil {
		return nil, err
	}
	var out []*moduleScan
	byRoot := map[string]*moduleScan{}
	for _, p := range pkgs {
		m := byRoot[p.Module.Dir]
		if m == nil {
			m = &moduleScan{root: p.Module.Dir, pkgs: map[string]bool{}}
			byRoot[p.Module.Dir] = m
			out = append(out, m)
		}
		es, err := scanContracts(p)
		if err != nil {
			return nil, err
		}
		rel := relPath(p)
		if rel == "" {
			rel = "."
		}
		m.pkgs[rel] = true
		m.entries = append(m.entries, es...)
	}
	return out, nil
}

// pkgGone tells if the directory of a package of the lock is gone.
func (m *moduleScan) scanned(pkg string) bool {
	if m.pkgs[pkg] {
		return true
	}
	_, err := os.Stat(filepath.Join(m.root, filepath.FromSlash(pkg)))
	return err != nil
}

// lockCmd is go2lean lock: it writes contracts.lock of each module.
func lockCmd(args []string, stdout io.Writer) error {
	mods, err := scanModules(args)
	if err != nil {
		return err
	}
	for _, m := range mods {
		path := filepath.Join(m.root, lockFile)
		entries := m.entries
		// The packages that were not scanned keep their entries.
		if old, err := readLock(path); err == nil {
			for _, e := range old {
				if !m.scanned(e.pkg) {
					entries = append(entries, e)
				}
			}
		} else if !errors.Is(err, os.ErrNotExist) {
			return err
		}
		if err := os.WriteFile(path, []byte(formatLock(entries)), 0o644); err != nil {
			return err
		}
		fmt.Fprintf(stdout, "%s: %d contracts locked. Commit it; a person must approve each change to it.\n", displayPath(path), len(entries))
	}
	return nil
}

// checkLock compares the contracts of the packages with the lock file of
// each module. It reports the changes, and returns an error if one of them
// fails the build.
func checkLock(args []string, stdout, stderr io.Writer) error {
	mods, err := scanModules(args)
	if err != nil {
		return err
	}
	failed := 0
	for _, m := range mods {
		path := filepath.Join(m.root, lockFile)
		lock, err := readLock(path)
		if errors.Is(err, os.ErrNotExist) {
			fmt.Fprintf(stdout, "go2lean check: no %s in %s, so a change to a contract is not detected. Run go2lean lock ./... and commit it, or pass -no-lock to hide this.\n", lockFile, displayPath(m.root))
			continue
		}
		if err != nil {
			return err
		}
		fails, notes := lockProblems(lock, m.entries, m.scanned)
		for _, n := range notes {
			fmt.Fprintln(stdout, "note:", n)
		}
		for _, f := range fails {
			fmt.Fprintln(stderr, f)
		}
		failed += len(fails)
	}
	if failed > 0 {
		return fmt.Errorf("%d contracts differ from %s. If a person accepts them, they run go2lean lock and commit it; an agent must not. To work locally, pass -no-lock", failed, lockFile)
	}
	return nil
}
