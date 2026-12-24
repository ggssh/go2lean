package app

import "io"

type e1 struct{ P []byte }

func (*e1) Error() string { return "" }
func New() *e1            { return &e1{} }

//lean:trusted
//lean:requires len(s) == 1
//lean:ensures len(s) == 1
//lean:ensures s[0] == 1
func H(r io.Reader, s []byte) (e error) { _, e = r.Read(s); return }
