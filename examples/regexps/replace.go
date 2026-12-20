package regexps

import "regexp"

// LiteralBytes compares literal replacement on bytes and strings.
//
//lean:requires len(src) < 1073741824 && len(repl) < 1073741824
//lean:ensures result0 == result1
func LiteralBytes(pattern string, src, repl []byte) (string, string) {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return "", ""
	}
	return string(re.ReplaceAllLiteral(src, repl)), re.ReplaceAllLiteralString(string(src), string(repl))
}

// ExpandBytes compares capture expansion on bytes and strings.
//
//lean:requires len(src) < 1048576 && len(repl) < 1048576
//lean:ensures result0 == result1
func ExpandBytes(pattern string, src, repl []byte) (string, string) {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return "", ""
	}
	return string(re.ReplaceAll(src, repl)), re.ReplaceAllString(string(src), string(repl))
}
