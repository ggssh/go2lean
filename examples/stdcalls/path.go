package stdcalls

import "path"

// CleanPath gives the shortest path name for p.
//
//lean:ensures len(result) > 0
//lean:ensures result == path.Clean(p)
func CleanPath(p string) string {
	return path.Clean(p)
}

// JoinTwo joins a and b with a '/'.
//
//lean:requires len(a) < 1<<61 && len(b) < 1<<61
//lean:ensures (len(result) == 0) == (len(a) == 0 && len(b) == 0)
func JoinTwo(a, b string) string {
	return path.Join(a, b)
}

// JoinAll joins the elements of parts. Bound both dimensions
// so that adding all byte lengths and separators cannot overflow.
//
//lean:requires len(parts) < 1<<30
//lean:requires forall i int :: 0 <= i && i < len(parts) ==> len(parts[i]) < 1<<30
func JoinAll(parts []string) string {
	return path.Join(parts...)
}

// SplitPath splits p after its last '/'.
//
//lean:ensures len(dir) + len(file) == len(p)
func SplitPath(p string) (dir, file string) {
	return path.Split(p)
}

// BaseDir gives the last element of p and the directory of p.
//
//lean:ensures len(base) > 0 && len(dir) > 0
//lean:ensures base == path.Base(p) && dir == path.Dir(p) && path.IsAbs(p) == (len(p) > 0 && p[0] == 47)
func BaseDir(p string) (base, dir string) {
	return path.Base(p), path.Dir(p)
}

// Extension gives the extension of the file name of p.
//
//lean:ensures len(result) == 0 || result[0] == 46
func Extension(p string) string {
	return path.Ext(p)
}

// Absolute tells if p starts with '/'.
//
//lean:ensures result == (len(p) > 0 && p[0] == 47)
func Absolute(p string) bool {
	return path.IsAbs(p)
}
