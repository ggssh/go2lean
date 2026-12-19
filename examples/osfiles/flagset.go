package osfiles

import "flag"

// FreshFlags reports the initial state of a local flag set.
//
//lean:ensures result0 == name && !result1 && result2 == 0
//lean:ensures result3 == 0 && result4 == "" && !result5
func FreshFlags(name string, i int) (string, bool, int, int, string, bool) {
	fs := flag.NewFlagSet(name, flag.ContinueOnError)
	return fs.Name(), fs.Parsed(), fs.NFlag(), fs.NArg(), fs.Arg(i), fs.Lookup(name) != nil
}

// FlagInfo reads a snapshot without registering flags or parsing input.
//
//lean:ensures result2 >= 0 && result3 >= 0
//lean:ensures (i < 0 || i >= result3) ==> result4 == ""
func FlagInfo(fs *flag.FlagSet, name string, i int) (string, bool, int, int, string, bool) {
	if fs == nil {
		return "", false, 0, 0, "", false
	}
	return fs.Name(), fs.Parsed(), fs.NFlag(), fs.NArg(), fs.Arg(i), fs.Lookup(name) != nil
}

// FlagArgs compares both ways to count the remaining arguments.
//
//lean:ensures result0 == result1
func FlagArgs(fs *flag.FlagSet) (int, int) {
	if fs == nil {
		return 0, 0
	}
	return fs.NArg(), len(fs.Args())
}

// EmptyFlags observes the zero value and Arg's negative-index short circuit.
//
//lean:ensures result0 == 0 && result1 == "" && result2
func EmptyFlags(name string) (int, string, bool) {
	var fs flag.FlagSet
	var absent *flag.FlagSet
	return fs.NFlag(), absent.Arg(-1), nil == fs.Lookup(name)
}
