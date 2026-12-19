package flagsetreject

import "flag"

func Escape(fs *flag.FlagSet) []string { return fs.Args() }

func Write(fs *flag.FlagSet) {
	a := fs.Args()
	a[0] = "changed"
}

func Parse(fs *flag.FlagSet) error { return fs.Parse(nil) }

func Lookup(fs *flag.FlagSet) *flag.Flag { return fs.Lookup("x") }

func Handler(fs *flag.FlagSet) { fs.Usage = nil }

func Variable(mode flag.ErrorHandling) *flag.FlagSet { return flag.NewFlagSet("set", mode) }
