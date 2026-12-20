package main

type Reader interface{ Read() int }
type Closer interface{ Close() int }
type Both interface {
	Reader
	Closer
}
type Dup interface {
	Reader
	Read() int
}
type Locker interface {
	Lock()
	Unlock()
}
type Mu struct{ n int }

func (m Mu) Lock()   {}
func (m Mu) Unlock() {}

type Dev struct{ n int }

func (d Dev) Read() int  { return d.n }
func (d Dev) Close() int { return d.n + 1 }

func asReader(b Both) Reader { return b }

func viaAny(x any) int {
	if b, ok := x.(Both); ok {
		return b.Read() + b.Close()
	}
	return -1
}

func F(n int) int {
	var b Both = Dev{n}
	r := asReader(b)
	var d Dup = Dev{n}
	var l Locker = Mu{}
	l.Lock()
	l.Unlock()
	return r.Read() + viaAny(Dev{n}) + viaAny(n) + d.Read() + b.Close()
}
