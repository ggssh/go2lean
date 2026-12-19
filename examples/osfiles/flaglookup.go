package osfiles

import "flag"

// FlagDetails reads a registered flag's metadata without calling its Value.
//
//lean:ensures !result3 ==> (result0 == "" && result1 == "" && result2 == "")
func FlagDetails(fs *flag.FlagSet, key string) (string, string, string, bool) {
	if fs == nil {
		return "", "", "", false
	}
	f := fs.Lookup(key)
	if f == nil {
		return "", "", "", false
	}
	return f.Name, f.Usage, f.DefValue, true
}

// FreshLookup checks whether a newly constructed set already has a flag.
//
//lean:ensures !result
func FreshLookup(name, key string) bool {
	fs := flag.NewFlagSet(name, flag.ContinueOnError)
	if f := fs.Lookup(key); f != nil {
		return true
	}
	return false
}
