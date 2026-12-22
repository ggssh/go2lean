package flagvar

import "flag"

type word string

func (w word) String() string { return string(w) }
func (w *word) Set(s string) error {
	*w = word(s)
	return nil
}

func Observe(args []string, initial string) (string, string, string, int, bool, bool) {
	fs := flag.NewFlagSet("var", flag.ContinueOnError)
	name := word(initial)
	var other string
	fs.Var(&name, "name", "custom value")
	fs.StringVar(&other, "other", "untouched", "")
	err := fs.Parse(args)
	return string(name), fs.Lookup("name").DefValue, other, fs.NFlag(), err == nil, err == flag.ErrHelp
}
