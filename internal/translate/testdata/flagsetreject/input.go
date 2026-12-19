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

func SetName(fs *flag.FlagSet) { f := fs.Lookup("x"); f.Name = "other" }

func FieldPointer(fs *flag.FlagSet) *string { return &fs.Lookup("x").Usage }

func Custom(fs *flag.FlagSet) string { f := fs.Lookup("x"); return f.Value.String() }

func Alias(fs *flag.FlagSet) string { f := fs.Lookup("x"); g := f; return g.DefValue }
