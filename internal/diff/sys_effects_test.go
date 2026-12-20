package diff

import (
	"bytes"
	"flag"
	"fmt"
	"io"
	"log"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"
)

// TestSysFlagNames uses a fresh FlagSet for each registration, as the
// package functions simply delegate to CommandLine. Each valid flag
// returns a non-nil pointer. Its value after parsing remains opaque.
func TestSysFlagNames(t *testing.T) {
	t.Parallel()
	var src, want strings.Builder
	src.WriteString(`import Go2Lean.Sys
open Go2Lean

def registration {α : Type} (m : GoM (Option α)) : IO Unit := do
  match m with
  | .ok (some _) => IO.println "pointer"
  | .error (.panic "invalid flag name") => IO.println "invalid"
  | _ => throw (IO.userError "unexpected registration outcome")

def checkName (name : GoString) : IO Unit := do
  registration (Std.flagString name default default)
  registration (Std.flagInt name 0 default)
  registration (Std.flagBool name false default)

def main : IO Unit := do
`)
	check := func(name string) {
		lit := strings.ReplaceAll(fmt.Sprint([]byte(name)), " ", ", ")
		fmt.Fprintf(&src, "  checkName (GoString.ofList %s)\n", lit)
		for _, register := range []func(*flag.FlagSet) bool{
			func(fs *flag.FlagSet) bool { return fs.String(name, "", "") != nil },
			func(fs *flag.FlagSet) bool { return fs.Int(name, 0, "") != nil },
			func(fs *flag.FlagSet) bool { return fs.Bool(name, false, "") != nil },
		} {
			func() {
				fs := flag.NewFlagSet("", flag.ContinueOnError)
				fs.SetOutput(io.Discard)
				defer func() {
					if p := recover(); p != nil {
						if msg := fmt.Sprint(p); !strings.HasSuffix(msg, " begins with -") && !strings.HasSuffix(msg, " contains =") {
							t.Fatalf("unexpected panic registering %q: %v", name, p)
						}
						fmt.Fprintln(&want, "invalid")
					}
				}()
				if !register(fs) {
					t.Fatal("nil flag pointer")
				}
				fmt.Fprintln(&want, "pointer")
			}()
		}
	}
	for _, name := range []string{"", "-", "-bad", "--bad", "a-b", "a=b", "a=", "=", "-=", "é", "\x00", "\xff=\x80", "\xff-"} {
		check(name)
	}
	rng := rand.New(rand.NewSource(530))
	for i := range 24 {
		b := make([]byte, 1+rng.Intn(12))
		rng.Read(b)
		if i%3 == 0 {
			b[0] = '-'
		} else if i%3 == 1 {
			b[rng.Intn(len(b))] = '='
		}
		check(string(b))
	}
	compareSysEffects(t, src.String(), want.String())
}

// TestSysEffectsChild runs in a subprocess so Print and Exit cannot affect
// the test runner. Reaching the end of a supposed exit path is a failure.
func TestSysEffectsChild(t *testing.T) {
	args := os.Args
	if len(args) < 3 || args[len(args)-2] != "--sys-effects-child" {
		return
	}
	arg := args[len(args)-1]
	switch arg {
	case "return":
		log.SetOutput(io.Discard)
		s := "ok"
		fmt.Print(s)
		fmt.Println(s)
		fmt.Printf("%s", s)
		fmt.Fprint(io.Discard, s)
		fmt.Fprintln(io.Discard, s)
		fmt.Fprintf(io.Discard, "%s", s)
		log.Print(s)
		log.Println(s)
		log.Printf("%s", s)
		io.Discard.Write([]byte(s))
		io.Copy(io.Discard, strings.NewReader(s))
		os.Args = os.Args[:1]
		flag.Parse()
		k := "GO2LEAN_SYS_EFFECTS"
		if os.Getenv(k) != os.Getenv(k) {
			t.Fatal("environment changed")
		}
		_ = time.Now()
		_ = time.Now()
		fmt.Println("returned")
		return
	case "Fatal":
		log.Fatal("ok")
	case "Fatalln":
		log.Fatalln("ok")
	case "Fatalf":
		log.Fatalf("%s", "ok")
	default:
		code, err := strconv.Atoi(arg)
		if err != nil {
			t.Fatal(err)
		}
		os.Exit(code)
	}
	t.Fatal("exit returned")
}

// Compare control flow only. Neither the output text, the times nor the
// environment value are specified by the statement and input models.
func TestSysEffects(t *testing.T) {
	t.Parallel()
	var src, want strings.Builder
	src.WriteString(`import Go2Lean.Sys
open Go2Lean

def observe (x : GoM Unit) : IO Unit := do
  match x with
  | .ok () => IO.println "return"
  | .error (.exit code) => IO.println s!"exit {code}"
  | _ => throw (IO.userError "unexpected panic")

def main : IO Unit := do
  let s := GoString.ofList [111,107]
  let fmt := GoString.ofList [37,115]
  let args := [fmtArg "string" s]
  let k := GoString.ofList [71,79,50,76,69,65,78,95,83,89,83,95,69,70,70,69,67,84,83]
  observe (do
    Std.fmtPrint args
    Std.fmtPrintln args
    Std.fmtPrintf fmt args
    Std.fmtFprint {} args
    Std.fmtFprintln {} args
    Std.fmtFprintf {} fmt args
    Std.logPrint args
    Std.logPrintln args
    Std.logPrintf fmt args
    Std.writerWrite {} (Slice.ofList [111,107])
    Std.ioCopy {} {}
    Std.flagParse
    let a ← Std.osGetenv k
    let b ← Std.osGetenv k
    if a ≠ b then throw (.panic "environment changed")
    let (_, w) ← Std.timeNow.run {tick := 5}
    let (_, w') ← Std.timeNow.run w
    if w'.tick ≠ 7 then throw (.panic "tick count"))
  observe (Std.logFatal args)
  observe (Std.logFatalln args)
  observe (Std.logFatalf fmt args)
`)
	actions := []string{"return", "Fatal", "Fatalln", "Fatalf"}
	for _, code := range []int{0, 1, 2, 63, 127, 255} {
		fmt.Fprintf(&src, "  observe (Std.osExit %d)\n", code)
		actions = append(actions, strconv.Itoa(code))
	}
	for _, arg := range actions {
		cmd := exec.Command(os.Args[0], "-test.run=^TestSysEffectsChild$", "--", "--sys-effects-child", arg)
		out, err := cmd.CombinedOutput()
		if err != nil {
			if _, ok := err.(*exec.ExitError); !ok {
				t.Fatal(err)
			}
		}
		if arg == "return" {
			if err != nil || !bytes.Contains(out, []byte("returned")) {
				t.Fatalf("child did not return: %v %s", err, out)
			}
			fmt.Fprintln(&want, "return")
		} else {
			if bytes.Contains(out, []byte("FAIL")) || bytes.Contains(out, []byte("PASS")) {
				t.Fatalf("child failed: %s", out)
			}
			fmt.Fprintln(&want, "exit", cmd.ProcessState.ExitCode())
		}
	}
	compareSysEffects(t, src.String(), want.String())
}

func compareSysEffects(t *testing.T, src, want string) {
	t.Helper()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	out, err := runLeanFile(lean, src, true)
	if err != nil {
		t.Fatal(err)
	}
	var got strings.Builder
	for _, line := range strings.Split(strings.TrimSuffix(out, "\n"), "\n") {
		switch line {
		case "GO2LEAN-PLACEHOLDER nowTime", "GO2LEAN-PLACEHOLDER envText", "GO2LEAN-PLACEHOLDER flagText", "GO2LEAN-PLACEHOLDER flagNumber", "GO2LEAN-PLACEHOLDER flagSwitch", "GO2LEAN-PLACEHOLDER flagParseExit":
			continue
		}
		fmt.Fprintln(&got, line)
	}
	if got.String() != want {
		t.Errorf("Go %q Lean %q", want, got.String())
	}
}
