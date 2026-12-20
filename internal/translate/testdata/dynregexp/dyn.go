package dynregexp

import "regexp"

// Ok says whether the pattern compiles.
func Ok(p string) bool {
	_, err := regexp.Compile(p)
	return err == nil
}
