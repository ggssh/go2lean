// Package lentlen calls methods with a pointer receiver on a value, whose
// result can share memory with the value, and reads only the length of the
// result, or if it is nil (Kit internal/proc/proc.go).
package lentlen

type Strings []string

type Task struct {
	Name    string
	Command Strings
	Sh      string
	Ports   map[string]int
	Next    *Task
}

//lean:requires t != nil
//lean:ensures len(t.Command) > 0 ==> len(result) > 0
func (t *Task) GetCommand() Strings {
	if len(t.Command) > 0 {
		return t.Command
	}
	if t.Sh != "" {
		return []string{"sh", "-c", t.Sh}
	}
	return nil
}

//lean:requires t != nil
//lean:ensures true
func (t *Task) GetPorts() map[string]int { return t.Ports }

//lean:ensures true
func (t *Task) Self() *Task { return t }

// command is the same as a function.
//
//lean:requires t != nil
//lean:ensures true
func command(t *Task) []string { return t.Command }

//lean:ensures len(t.Command) > 0 ==> result == 1
func New(t Task) int {
	if len(t.GetCommand()) > 0 {
		return 1
	}
	return 0
}

// Write changes the value between two calls.
//
//lean:ensures true
func Write(cmd []string, sh string) (int, int) {
	t := Task{Sh: sh}
	a := len(t.GetCommand())
	t.Command = append(t.Command, "x")
	t.Sh = "y"
	return a, len((t.GetCommand())) + len(command(&t)) + len(cmd)
}

//lean:ensures true
func Ports(m map[string]int) bool {
	t := Task{Name: "a"}
	if len(m) > 0 {
		t.Ports = map[string]int{"a": 1}
	}
	return t.GetPorts() == nil && len(t.GetPorts()) == 0 && nil != t.Self()
}

func Command(cmd, sh string) int {
	t := Task{Sh: sh}
	if cmd != "" {
		t.Command = append(t.Command, cmd)
	}
	return New(t)
}
