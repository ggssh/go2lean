// Package reflectdepset: it calls a method Set of any value.
package reflectdepset

//lean:trusted
func Set[S any](v any, x S) { v.(interface{ Set(S) }).Set(x) }
