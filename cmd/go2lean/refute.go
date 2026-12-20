package main

import (
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"github.com/kitproj/go2lean/internal/diff"
)

// refute runs go2lean refute (issue #115) on the function target, such as
// ./mypkg.F, with the Go literals args. It runs gen on the package and
// builds its generated module, which the theorem imports. cells make the
// nodes of the heap that pointer arguments name (issue #327). The exit code is 0
// if Lean proved that the contract is false for the inputs.
func refute(target string, args, cells []string, keep bool, stdout io.Writer) (int, error) {
	dir, name, err := splitTarget(target)
	if err != nil {
		return 2, err
	}
	pkgs, err := goPackages([]string{dir})
	if err != nil {
		return 1, err
	}
	pkg := pkgs[0]
	p, err := openProject(pkg.Module.Dir, pkg.Module.Path)
	if err != nil {
		return 1, err
	}
	if err := p.genTarget(pkg, io.Discard); err != nil {
		return 1, err
	}
	if err := p.saveRoots(); err != nil {
		return 1, err
	}
	gen := pkg.names().GenModule
	cmd := exec.Command("lake", "build", gen)
	cmd.Dir = p.dir
	if out, err := cmd.CombinedOutput(); err != nil {
		return 1, fmt.Errorf("lake build %s: %v\n%s", gen, err, out)
	}
	r, err := diff.Refute(pkg.Dir, name, args, p.dir, cells...)
	if err != nil {
		return 1, err
	}
	r.Print(stdout)
	if !r.Proved {
		return 1, nil
	}
	if keep {
		path := filepath.Join(pkg.Dir, pkg.Name+"_refute.lean")
		if err := writeFile(path, r.Theorem); err != nil {
			return 1, err
		}
		fmt.Fprintf(stdout, "  Wrote %s; check it with lake env lean %s\n", displayPath(path), relTo(p.dir, path))
	}
	return 0, nil
}

// relTo gives path relative to dir, if it is in dir.
func relTo(dir, path string) string {
	if rel, err := filepath.Rel(dir, path); err == nil && !strings.HasPrefix(rel, "..") {
		return filepath.ToSlash(rel)
	}
	return path
}

// splitTarget splits dir.F into the package directory and the function: the
// first dot of the last element of the path. F can be a method, T.M. A dir
// that is not a directory can be the name of the package in the current
// directory: abs.Abs in examples/abs.
func splitTarget(target string) (dir, name string, err error) {
	slash := strings.LastIndex(target, "/") + 1
	dot := strings.Index(target[slash:], ".")
	if dot <= 0 || slash+dot+1 >= len(target) {
		return "", "", fmt.Errorf("%s: write the package directory and the function, as ./mypkg.F or ./mypkg.T.M", target)
	}
	dir, name = target[:slash+dot], target[slash+dot+1:]
	if fi, err := os.Stat(dir); err == nil && fi.IsDir() {
		return dir, name, nil
	}
	if !strings.Contains(dir, "/") {
		if pkgs, err := goList(".", "."); err == nil && pkgs[0].Name == dir {
			return ".", name, nil
		}
	}
	return "", "", fmt.Errorf("%s: %s is not a directory, nor the name of the package in the current directory", target, dir)
}
