package p

import (
	"bytes"
	"encoding/csv"
	"os"
	"strings"
)

func ReturnErr(s string) ([]string, error) {
	return csv.NewReader(strings.NewReader(s)).Read()
}

func ErrText(s string) string {
	_, err := csv.NewReader(strings.NewReader(s)).Read()
	if err != nil {
		return err.Error()
	}
	return ""
}

func Twice(s string) int {
	r := csv.NewReader(strings.NewReader(s))
	a, _ := r.Read()
	b, _ := r.Read()
	return len(a) + len(b)
}

func Loop(s string) int {
	r := csv.NewReader(strings.NewReader(s))
	n := 0
	for i := 0; i < 3; i++ {
		a, _ := r.Read()
		n += len(a)
	}
	return n
}

func Comma(s string) int {
	r := csv.NewReader(strings.NewReader(s))
	r.Comma = ';'
	a, _ := r.Read()
	return len(a)
}

func Stdin() int {
	a, _ := csv.NewReader(os.Stdin).Read()
	return len(a)
}

func Used(s string) int {
	rd := strings.NewReader(s)
	rd.ReadByte()
	a, _ := csv.NewReader(rd).Read()
	return len(a)
}

func All(s string) int {
	a, _ := csv.NewReader(strings.NewReader(s)).ReadAll()
	return len(a)
}

func Param(r *csv.Reader) int {
	a, _ := r.Read()
	return len(a)
}

func EarlyRead(vals []string) string {
	b := &bytes.Buffer{}
	w := csv.NewWriter(b)
	w.Write(vals)
	s := b.String()
	w.Flush()
	return s
}

func CondFlush(vals []string, c bool) string {
	b := &bytes.Buffer{}
	w := csv.NewWriter(b)
	w.Write(vals)
	if c {
		w.Flush()
	}
	return b.String()
}

func WErr(vals []string) error {
	b := &bytes.Buffer{}
	w := csv.NewWriter(b)
	w.Write(vals)
	w.Flush()
	return w.Error()
}

func Semi(vals []string) string {
	var b bytes.Buffer
	w := csv.NewWriter(&b)
	w.Comma = ';'
	w.Write(vals)
	w.Flush()
	return b.String()
}

func Prefilled(vals []string) string {
	b := bytes.NewBufferString("x")
	w := csv.NewWriter(b)
	w.Write(vals)
	w.Flush()
	return b.String()
}

func NoFlush(vals []string) string {
	b := &bytes.Buffer{}
	w := csv.NewWriter(b)
	w.Write(vals)
	return b.String()
}
