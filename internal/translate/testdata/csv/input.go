package p

import (
	"bytes"
	"encoding/csv"
	"io"
	"strings"
)

// First gives the first record of s.
func First(s string) []string {
	record, err := csv.NewReader(strings.NewReader(s)).Read()
	if err != nil {
		return nil
	}
	return record
}

// Fields reads through variables, as pflag does.
func Fields(val string) (int, bool) {
	stringReader := strings.NewReader(val)
	csvReader := csv.NewReader(stringReader)
	record, err := csvReader.Read()
	if err == io.EOF {
		return 0, true
	}
	return len(record), err == nil
}

// Line writes one record.
func Line(vals []string) string {
	b := &bytes.Buffer{}
	w := csv.NewWriter(b)
	err := w.Write(vals)
	if err != nil {
		return ""
	}
	w.Flush()
	return strings.TrimSuffix(b.String(), "\n")
}

// Lines writes two records to a buffer value.
func Lines(a, b []string) string {
	var buf bytes.Buffer
	w := csv.NewWriter(&buf)
	w.Write(a)
	w.Write(b)
	w.Flush()
	return buf.String()
}
