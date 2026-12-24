// Package embptrlit is of another module than its user.
package embptrlit

type Pure struct{ S string }

func (p Pure) Error() string { return "p " + p.S }

type Emb struct{ *Pure }
