package regexps

import "regexp"

// LiteralBytes compares literal replacement on bytes and strings.
//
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
//lean:ensures result0 == result1
func ExpandBytes(pattern string, src, repl []byte) (string, string) {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return "", ""
	}
	return string(re.ReplaceAll(src, repl)), re.ReplaceAllString(string(src), string(repl))
}
