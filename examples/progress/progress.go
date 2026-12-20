// Package progress is a copy of the Progress type of argo-workflows v3.7.18
// (pkg/apis/workflow/v1alpha1/progress.go), of RecoverIndexFromNodeName
// (util/util.go) and of generateNodeName (workflow/controller/operator.go),
// for go2lean issues #113, #114, #116 and #125.
//
// The contracts convert between Progress and string (#113). M has a fix:
// in argo-workflows it panics on a string with no "/", such as "50", so
// ParseProgress panics too. The proofs of RecoverIndexFromNodeName and of
// the length of a text of fmt.Sprintf reached "maximum recursion depth" in
// go_verify before #114. NewProgress and GenerateNodeName need the text of
// fmt.Sprintf (#125), and GenerateNodeName a strings.Replacer (#116).
package progress

import (
	"fmt"
	"strconv"
	"strings"
)

// Progress in N/M format. N is number of task complete. M is number of tasks.
type Progress string

const (
	ProgressUndefined = Progress("")
	ProgressZero      = Progress("0/0") // zero value (not the same as "no progress)
	ProgressDefault   = Progress("0/1")
)

//lean:requires len(s) < 1000000000000
//lean:ensures string(result0) == s && result0 == Progress(s)
//lean:ensures result1 ==> result0 != ProgressUndefined
func ParseProgress(s string) (Progress, bool) {
	v := Progress(s)
	return v, v.IsValid()
}

//lean:requires len(string(in)) < 1000000000000
//lean:ensures len(result) >= 1
func (in Progress) parts() []string {
	return strings.SplitN(string(in), "/", 2)
}

//lean:requires len(string(in)) < 1000000000000
//lean:weak a contract cannot call parseInt64 or in.parts(), and the model of strconv.ParseInt gives no value for a literal, so the contract cannot say the number that N reads
func (in Progress) N() int64 {
	return parseInt64(in.parts()[0])
}

// M is 0 for a string with no "/". argo-workflows reads parts()[1], which
// panics.
//
//lean:requires len(string(in)) < 1000000000000
func (in Progress) M() int64 {
	p := in.parts()
	if len(p) < 2 {
		return 0
	}
	return parseInt64(p[1])
}

//lean:requires len(string(in)) < 1000000000000
//lean:ensures result ==> string(in) != ""
//lean:weak a contract cannot call N and M, and the model of strconv.ParseInt gives no value for a literal, so the contract cannot say which strings are valid, only that "" is not
func (in Progress) IsValid() bool {
	return in != "" && in.N() >= 0 && in.N() <= in.M() && in.M() > 0
}

// NewProgress is the code of argo-workflows. The model knows the text of
// fmt.Sprintf("%v/%v", n, m) (issue #125): at most 21 bytes for each
// number and 5 for the format, so ParseProgress gets a short string. The
// proof file also shows the text: strconv.Itoa(n) + "/" + strconv.Itoa(m).
//
//lean:ensures len(string(result0)) <= 47
//lean:ensures result1 ==> result0 != ProgressUndefined
func NewProgress(n, m int64) (Progress, bool) {
	return ParseProgress(fmt.Sprintf("%v/%v", n, m))
}

func parseInt64(s string) int64 {
	v, _ := strconv.ParseInt(s, 10, 64)
	return v
}

// RecoverIndexFromNodeName is the code of argo-workflows. It panics on
// "a:b(c", where ":" is before "(", so the contract asks for the other
// order.
//
//lean:requires strings.Index(name, "(") < 0 || strings.Index(name, ":") < 0 || strings.Index(name, "(") < strings.Index(name, ":")
//lean:ensures (strings.Index(name, "(") < 0 || strings.Index(name, ":") < 0) ==> result == -1
func RecoverIndexFromNodeName(name string) int {
	startIndex := strings.Index(name, "(")
	endIndex := strings.Index(name, ":")
	if startIndex < 0 || endIndex < 0 {
		return -1
	}
	out, err := strconv.Atoi(name[startIndex+1 : endIndex])
	if err != nil {
		return -1
	}
	return out
}

// GenerateNodeName is generateNodeName of argo-workflows
// (workflow/controller/operator.go), with desc a string. It removes the
// parentheses of desc with a strings.Replacer (issue #116), and checks its
// text with RecoverIndexFromNodeName, which needs the text of fmt.Sprintf
// (issue #125). The contract asks for a name with no "(" and no ":": with
// "a:b" the ":" is before the "(", and the slice expression of
// RecoverIndexFromNodeName panics, in argo-workflows too.
//
//lean:requires len(name) < 1000000000000 && len(desc) < 1000000000000
//lean:requires !strings.Contains(name, "(") && !strings.Contains(name, ":")
//lean:weak the contract does not give the text of the name, which a strings.Replacer and fmt.Sprintf make: it says that the function does not panic. The mutant that deletes the check of RecoverIndexFromNodeName is equivalent for the inputs that the contract allows
func GenerateNodeName(name string, index int, desc string) string {
	cleanName := strings.NewReplacer("(", "", ")", "").Replace(fmt.Sprint(desc))
	newName := fmt.Sprintf("%s(%d:%v)", name, index, cleanName)
	if out := RecoverIndexFromNodeName(newName); out != index {
		panic(fmt.Sprintf("unrecognized node name %s, expected %d, got %d", newName, index, out))
	}
	return newName
}
