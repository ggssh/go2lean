package osmodels

import (
	"flag"
	"io"
	"log"
	"os"
	"sync"
	"time"
)

type Server struct {
	once sync.Once
	n    int
}

func (s *Server) setup() { s.n = 1 }

//lean:ensures s.n == lean_old(s.n)
func (s *Server) Start() {
	s.once.Do(func() {})
	log.Printf("start %d", s.n)
}

//lean:may_panic
func Copy(from, to string) error {
	in, err := os.Open(from)
	if err != nil {
		return err
	}
	defer in.Close()
	out, err := os.Create(to)
	if err != nil {
		return err
	}
	defer out.Close()
	_, _ = io.Copy(out, in)
	return out.Sync()
}

func Load(name string) ([]byte, error) {
	data, err := os.ReadFile(name)
	if err != nil {
		return nil, err
	}
	return data, nil
}

func Save(name string, data []byte) error {
	if err := os.MkdirAll("out", 0o755); err != nil {
		return err
	}
	return os.WriteFile(name, data, 0o644)
}

func Everything(r io.Reader) (int, error) {
	b, err := io.ReadAll(r)
	return len(b), err
}

func Size(name string) (int64, bool, string) {
	fi, err := os.Stat(name)
	if err != nil {
		return 0, false, ""
	}
	return fi.Size(), fi.IsDir(), fi.Name()
}

func Tidy(name string) error {
	if err := os.Remove(name); err != nil {
		return err
	}
	_, err := os.Getwd()
	return err
}

func Owner() int {
	return os.Getuid()*1000 + os.Getgid()
}

func Fill(f *os.File, buf []byte) int {
	n, err := f.Read(buf)
	if err != nil {
		return 0
	}
	return n
}

func Write(f *os.File, s string) {
	f.WriteString(s)
	io.WriteString(f, s)
	f.Write([]byte(s))
}

func Env() (string, bool, int) {
	v, ok := os.LookupEnv("HOME")
	return v, ok, len(os.Args) + len(os.Environ())
}

func SetEnv() error {
	if err := os.Setenv("A", "b"); err != nil {
		return err
	}
	return os.Unsetenv("A")
}

func Flags() (string, int) {
	var name string
	var count int
	var verbose bool
	var wait time.Duration
	flag.StringVar(&name, "name", "x", "the name")
	flag.IntVar(&count, "n", 1, "a count")
	flag.BoolVar(&verbose, "v", false, "verbose")
	flag.DurationVar(&wait, "wait", time.Second, "wait")
	timeout := flag.Duration("timeout", time.Second, "timeout")
	flag.Parse()
	if verbose && *timeout > wait {
		return name, count
	}
	if flag.NArg() > 0 {
		return flag.Arg(0), len(flag.Args())
	}
	return name, count
}

func Logging(w io.Writer) *log.Logger {
	log.SetFlags(0)
	log.SetPrefix("x: ")
	log.SetOutput(w)
	l := log.New(w, "p: ", log.LstdFlags|log.Lshortfile)
	l.SetFlags(log.LstdFlags)
	l.SetPrefix("q: ")
	l.Println("hello")
	l.Print("a", 1)
	return l
}

//lean:may_panic
func Die(l *log.Logger, bad bool) {
	if bad {
		l.Panicf("bad %v", bad)
	}
	log.Panicln("x")
}

//lean:may_panic
func Fatal(l *log.Logger) {
	l.Fatalf("x")
}

func Defers(l *log.Logger) {
	defer l.Println("done")
}
