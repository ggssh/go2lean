// Package embptr is of another module than its user.
package embptr

type Pure struct{ S string }

func (p Pure) Error() string { return "p " + p.S }

type Emb struct{ *Pure }

func Get() error { return Emb{} }
