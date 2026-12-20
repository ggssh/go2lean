package translate

import (
	"fmt"
	"path"
	"strings"
	"unicode"
)

// The Lean names of a package (issue #110). The Lean files of a package are
// next to its Go files: <dir>/<pkg>_gen.lean, which go2lean writes, and
// <dir>/<pkg>_proofs.lean, which a person writes. One Lake project at the
// root of the Go module builds them, with srcDir ".".
//
// Lake finds the file of a Lean module from its name, part by part, so the
// module name is the path of the file: examples/abs/abs_gen.lean is the
// module examples.abs.abs_gen. A part that is not a Lean identifier is
// written in «», as Lean writes it: go-toml/x/x_gen.lean is
// «go-toml».x.x_gen.
//
// The namespace of the package, which has the names that a proof uses, comes
// from the same path by a fixed mapping of each part (see LeanPart):
// go-toml/x is go_toml.x. Two packages of a module must not map to one
// namespace; go2lean checks it.

// Names are the Lean names of a package.
type Names struct {
	GenModule   string // the module of the generated file
	ProofModule string // the module of the proof file
	Namespace   string // the namespace of the declarations
}

// reservedParts are the names of Lean and Lake that a namespace part must
// not be, in addition to the keywords.
var reservedParts = map[string]bool{
	"Lean": true, "Init": true, "Std": true, "Lake": true, "Go2Lean": true,
	"mutual": true, "axiom": true, "attribute": true, "export": true,
	"extends": true, "nomatch": true, "nofun": true, "termination_by": true,
	"decreasing_by": true, "set_option": true, "opaque": true, "omit": true,
	"include": true, "lemma": true,
}

// LeanPart maps one part of the path of a package, or a package name, to a
// Lean name (issue #110):
//   - each character that cannot be in a Lean identifier becomes _:
//     go-toml is go_toml, yaml.v3 is yaml_v3;
//   - a part that starts with a digit gets a leading _: 2d is _2d;
//   - a part that is a Lean keyword or a name of Lean or Lake (end, fun, in,
//     Lean, Std, Go2Lean, ...) gets a trailing _: end is end_.
//
// The mapping is not one to one (go-toml and go_toml are both go_toml), so
// go2lean checks that no two packages of a module have one namespace.
func LeanPart(s string) string {
	var b strings.Builder
	for _, r := range s {
		if r == '_' || unicode.IsLetter(r) || unicode.IsDigit(r) {
			b.WriteRune(r)
		} else {
			b.WriteRune('_')
		}
	}
	out := b.String()
	if out == "" || unicode.IsDigit([]rune(out)[0]) {
		out = "_" + out
	}
	if leanKeywords[out] || reservedParts[out] {
		out += "_"
	}
	return out
}

// modulePart gives one part of a Lean module name: the name of a directory
// or a file, in «» if it is not a Lean identifier.
func modulePart(s string) string {
	if isLeanIdent(s) && !leanKeywords[s] && !reservedParts[s] {
		return s
	}
	return "«" + s + "»"
}

// isLeanIdent tells if s is a Lean identifier without «».
func isLeanIdent(s string) bool {
	for i, r := range s {
		switch {
		case r == '_' || unicode.IsLetter(r):
		case i > 0 && unicode.IsDigit(r):
		default:
			return false
		}
	}
	return s != ""
}

// relPath gives the path of a package relative to the root of its module,
// with / and no leading ./, or "" for the package at the root. A package
// that is not in the module is named by its full path.
func relPath(pkgPath, modPath string) string {
	if modPath != "" && pkgPath == modPath {
		return ""
	}
	if modPath != "" && strings.HasPrefix(pkgPath, modPath+"/") {
		return pkgPath[len(modPath)+1:]
	}
	return strings.Trim(path.Clean("/"+pkgPath), "/")
}

// PackageNames gives the Lean names of the package with the path rel from
// the root of its module (with /, "" for the root) and the name pkg.
func PackageNames(rel, pkg string) Names {
	var mod, ns []string
	if rel != "" && rel != "." {
		for _, p := range strings.Split(rel, "/") {
			mod = append(mod, modulePart(p))
			ns = append(ns, LeanPart(p))
		}
	}
	if len(ns) == 0 {
		ns = []string{LeanPart(pkg)}
	}
	prefix := strings.Join(mod, ".")
	if prefix != "" {
		prefix += "."
	}
	return Names{
		GenModule:   prefix + modulePart(pkg+"_gen"),
		ProofModule: prefix + modulePart(pkg+"_proofs"),
		Namespace:   strings.Join(ns, "."),
	}
}

// libNames gives the Lean names of a copy of a standard library package in
// std/, in the Go2Lean library.
func libNames(pkg string) Names {
	m := pascal(pkg)
	return Names{
		GenModule:   LibRoot + ".Gen." + m,
		ProofModule: LibRoot + ".Proofs." + m,
		Namespace:   LibRoot + "." + m,
	}
}

// GenFile and ProofFileName give the names of the Lean files of a package,
// in its directory.
func GenFile(pkg string) string       { return pkg + "_gen.lean" }
func ProofFileName(pkg string) string { return pkg + "_proofs.lean" }

// NameClash is the error when two packages of a module have one namespace.
func NameClash(ns, a, b string) error {
	return fmt.Errorf("the packages %s and %s both have the Lean namespace %s: rename one of the directories (go2lean maps each character that cannot be in a Lean name to _)", a, b, ns)
}

// GenHeader is the first line of a generated file: the standard header of
// generated Go code, as a Lean comment, so that linters, editors and
// reviewers treat the file as generated.
const GenHeader = "-- Code generated by go2lean. DO NOT EDIT.\n"

// Pascal gives s in Pascal case (the old go2lean named the Lean modules of a
// package so: abs is Abs).
func Pascal(s string) string { return pascal(s) }
