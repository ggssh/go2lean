package fmtstringerpure

import (
	"fmt"
	"strconv"
	"strings"
)

// Pure String and Error methods still translate.
type Pt struct{ X, Y int }

func (p Pt) String() string { return "(" + strconv.Itoa(p.X) + "," + strconv.Itoa(p.Y) + ")" }

type Code int

func (c Code) String() string {
	switch c {
	case 0:
		return "zero"
	}
	return "code " + strconv.Itoa(int(c))
}

type NotFound struct{ Name string }

func (e *NotFound) Error() string { return fmt.Sprintf("%s not found", e.Name) }

type List struct{ Items []string }

func (l List) String() string {
	var sb strings.Builder
	for i, s := range l.Items {
		if i > 0 {
			sb.WriteString(", ")
		}
		sb.WriteString(s)
	}
	return sb.String()
}

//lean:ensures true
func Show(p Pt, c Code, l List) {
	fmt.Println(p, c, l)
}

//lean:ensures true
func Err(name string) string {
	var err error = &NotFound{Name: name}
	return fmt.Sprintf("%v", err)
}
