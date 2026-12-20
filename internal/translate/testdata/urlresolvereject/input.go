package urlresolvereject

import "regexp"

// Count changes a captured variable in the callback.
func Count(s string) int {
	re, err := regexp.Compile(`[0-9]+`)
	if err != nil {
		return 0
	}
	n := 0
	re.ReplaceAllStringFunc(s, func(m string) string {
		n++
		return m
	})
	return n
}
