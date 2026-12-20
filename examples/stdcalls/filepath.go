package stdcalls

import "path/filepath"

// FileClean gives the shortest path name for p, as path.Clean does where
// the separator is '/'.
//
//lean:ensures len(result) > 0
//lean:ensures result == filepath.Clean(p)
func FileClean(p string) string {
	return filepath.Clean(p)
}

// FileJoin joins dir and name with a '/'.
//
//lean:requires len(dir) < 1<<61 && len(name) < 1<<61
//lean:ensures (len(result) == 0) == (len(dir) == 0 && len(name) == 0)
func FileJoin(dir, name string) string {
	return filepath.Join(dir, name)
}

// FileJoinAll joins the elements of parts. Bound both dimensions
// so that adding all byte lengths and separators cannot overflow.
//
//lean:requires len(parts) < 1<<30
//lean:requires forall i int :: 0 <= i && i < len(parts) ==> len(parts[i]) < 1<<30
func FileJoinAll(parts []string) string {
	return filepath.Join(parts...)
}

// FileSplit splits p after its last '/'.
//
//lean:ensures len(dir) + len(file) == len(p)
func FileSplit(p string) (dir, file string) {
	return filepath.Split(p)
}

// FileBaseDir gives the last element of p and the directory of p.
//
//lean:ensures len(base) > 0 && len(dir) > 0
//lean:ensures base == filepath.Base(p) && dir == filepath.Dir(p) && filepath.IsAbs(p) == (len(p) > 0 && p[0] == 47)
func FileBaseDir(p string) (base, dir string) {
	return filepath.Base(p), filepath.Dir(p)
}

// FileExt gives the extension of the file name of p.
//
//lean:ensures len(result) == 0 || result[0] == 46
func FileExt(p string) string {
	return filepath.Ext(p)
}

// Slashes converts p to slashes and back: where the separator is '/', both
// give p.
//
//lean:ensures result == p
func Slashes(p string) string {
	return filepath.FromSlash(filepath.ToSlash(p))
}
