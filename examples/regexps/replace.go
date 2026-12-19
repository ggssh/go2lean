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
