package redeclnamedresult

type Addr struct{ b []byte }

func parse(s string) (Addr, bool) { return Addr{}, s != "" }

// := that reuses the named result peer and declares ok: the identifier peer
// has no entry in types.Info.Types. It used to crash the translator (issue
// #764).
func Peer(s string) (peer Addr, untrusted bool) {
	peer, ok := parse(s)
	if !ok {
		return Addr{}, true
	}
	return peer, false
}
