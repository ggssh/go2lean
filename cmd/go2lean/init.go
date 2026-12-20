package main

import (
	_ "embed"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"runtime/debug"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

//go:embed assets/lean-toolchain
var leanToolchain string

// lakefileTemplate is the lakefile.toml of a Go module. The Lean files are
// next to the Go files, so srcDir is the module root, and roots lists the
// Lean modules of the packages: go2lean gen adds them.
const lakefileTemplate = `name = "%[1]s"
defaultTargets = ["Verify"]

[leanOptions]
autoImplicit = false
# Std.WP, vcgen and the loop invariant syntax are experimental in Lean 4.36.
experimental.vcgen = true
experimental.intrinsic = true

[[require]]
name = "go2lean"
git = "https://github.com/kitproj/go2lean"
rev = "%[2]s"
subDir = "lean"

# The Lean files of each package are next to its Go files:
# <dir>/<pkg>_gen.lean (made by go2lean gen) and <dir>/<pkg>_proofs.lean.
[[lean_lib]]
name = "Verify"
srcDir = "."
# go2lean gen adds the Lean modules of each package that it translates. (They
# are roots, not globs: Lake 4.36 cannot read a glob with a name in «».)
roots = []
`

// libraryRev is the git revision of the Go2Lean Lean library that a new
// project uses: the tag of this release (such as v0.1.0), or main for a
// build that is not a release.
func libraryRev() string {
	v := buildVersion()
	if m := pseudoRE.FindStringSubmatch(v); m != nil {
		return commitRev(m[1], vcsRevision())
	}
	return revOf(v)
}

// vcsRevision is the commit that this go2lean was built from, when go build
// recorded it (a build in a clone), or "".
func vcsRevision() string {
	if bi, ok := debug.ReadBuildInfo(); ok {
		for _, s := range bi.Settings {
			if s.Key == "vcs.revision" {
				return s.Value
			}
		}
	}
	return ""
}

// commitRev gives the rev for a commit that only a pseudo-version names
// (short is its first 12 characters). lake fetches a rev with git fetch,
// which takes a tag, a branch or a full 40-character hash, and refuses an
// abbreviated hash. So the rev is the full hash if the build recorded it,
// and otherwise main.
func commitRev(short, full string) string {
	if len(full) == 40 && strings.HasPrefix(full, short) {
		return full
	}
	return "main"
}

// pseudoRE is a pseudo-version, such as v0.0.0-20261219225627-6454aa1574e9,
// with the +dirty that go build adds to a tree with changes.
var pseudoRE = regexp.MustCompile(`^v\d+\.\d+\.\d+-(?:[0-9A-Za-z.-]*\.)?\d{14}-([0-9a-f]{12})(?:\+dirty)?$`)

// revOf gives the git revision of the library for a version: a release tag
// is used as it is. A pseudo-version is not a tag (lake cannot fetch it) and
// has only an abbreviated hash (lake cannot fetch that either): see libraryRev.
func revOf(v string) string {
	if pseudoRE.MatchString(v) {
		return "main"
	}
	if strings.HasPrefix(v, "v") {
		return v
	}
	return "main"
}

// docsURL is the guide to writing contracts and fixing proofs, for people
// and for coding agents, at the version of this go2lean.
func docsURL() string {
	return "https://github.com/kitproj/go2lean/blob/" + libraryRev() + "/docs/agents.md"
}

// lakePackageName gives the name of the Lake package of a Go module: the
// last part of the module path.
func lakePackageName(modPath string) string {
	name := translate.LeanPart(modPath[strings.LastIndex(modPath, "/")+1:])
	if name == "go2lean" {
		// The name of the library that it requires.
		name += "_module"
	}
	return name
}

// initProject makes the Lake project of the Go module in dir, next to its
// go.mod. It does not change a file that is there, but it adds .lake/ to a
// .gitignore that does not have it.
func initProject(dir, modPath string, stdout io.Writer) error {
	files := []struct{ name, content string }{
		{"lean-toolchain", leanToolchain},
		{"lakefile.toml", fmt.Sprintf(lakefileTemplate, lakePackageName(modPath), libraryRev())},
	}
	for _, f := range files {
		path := filepath.Join(dir, f.name)
		if _, err := os.Stat(path); err == nil {
			fmt.Fprintf(stdout, "%s: is there, not changed\n", displayPath(path))
			continue
		} else if !errors.Is(err, os.ErrNotExist) {
			return err
		}
		if err := writeFile(path, f.content); err != nil {
			return err
		}
		fmt.Fprintf(stdout, "%s: made\n", displayPath(path))
	}
	ignore := filepath.Join(dir, ".gitignore")
	b, err := os.ReadFile(ignore)
	if err != nil && !errors.Is(err, os.ErrNotExist) {
		return err
	}
	if !strings.Contains("\n"+string(b), "\n.lake/") && !strings.Contains("\n"+string(b), "\n/.lake/") {
		s := string(b)
		if s != "" && !strings.HasSuffix(s, "\n") {
			s += "\n"
		}
		if err := writeFile(ignore, s+".lake/\n"); err != nil {
			return err
		}
		fmt.Fprintf(stdout, "%s: added .lake/\n", displayPath(ignore))
	}
	if _, err := os.Stat(filepath.Join(dir, "lean", "lakefile.toml")); err == nil {
		fmt.Fprintf(stdout, "\n%s has a Lean project of an older go2lean. Before the first gen, run\n"+
			"go2lean init -migrate: it moves each proof file to <dir>/<pkg>_proofs.lean and changes its\n"+
			"imports and namespace. (gen makes a stub proof file for each package, and -migrate does not\n"+
			"overwrite a file.)\n\n",
			displayPath(filepath.Join(dir, "lean")))
	}
	fmt.Fprintln(stdout, "Next: add //lean: contracts to your Go functions, then go2lean check ./...")
	fmt.Fprintln(stdout, "Coding agents and people: read the docs here:", docsURL())
	return nil
}
