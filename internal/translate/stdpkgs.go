package translate

import (
	"os"
	"os/exec"
	"strings"
	"sync"
)

// The packages of the standard library (issue #658).
//
// A module path need not have a dot: `module myapp` is a module, and its
// package myapp/a is not of the standard library, though its first element
// has no dot, as std paths do not. A guard that took such a package for the
// standard library skipped its methods (the fmt guard: a String with an
// effect), so the standard library is what `go list std` lists, and what go
// list marks Standard when it loads a package (loadPackages), not a path
// with no dot.

var (
	stdOnce  sync.Once
	stdList  map[string]bool // go list std; nil if it failed
	stdExtra sync.Map        // the packages that go list marked Standard
)

// stdPackages runs go list std once.
func stdPackages() map[string]bool {
	stdOnce.Do(func() {
		cmd := exec.Command("go", "list", "-e", "std")
		// Out of any module, so a go.mod of the current directory (its
		// toolchain line) does not change what is listed.
		cmd.Dir = os.TempDir()
		out, err := cmd.Output()
		if err != nil {
			return
		}
		set := map[string]bool{}
		for _, l := range strings.Split(string(out), "\n") {
			if l = strings.TrimSpace(l); l != "" {
				set[l] = true
			}
		}
		if len(set) > 0 {
			stdList = set
		}
	})
	return stdList
}

// addStdPackage records a package that go list marked Standard when it
// loaded a package: the toolchain of the module can be newer than the go in
// PATH.
func addStdPackage(path string) { stdExtra.Store(path, true) }

// IsStdPath is isStdPath, for the tests of package diff.
func IsStdPath(path string) bool { return isStdPath(path) }

// isStdPath tells if an import path is of the standard library. If go list
// std failed, it falls back to the old rule: its first element has no dot.
func isStdPath(path string) bool {
	if _, ok := stdExtra.Load(path); ok {
		return true
	}
	if set := stdPackages(); set != nil {
		return set[path]
	}
	first, _, _ := strings.Cut(path, "/")
	return !strings.Contains(first, ".")
}
