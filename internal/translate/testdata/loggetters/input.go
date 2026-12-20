package loggetters

import (
	"flag"
	"log"
)

// Flags reads the flags of the standard logger and of a logger.
//
//lean:ensures true
func Flags(l *log.Logger) int {
	return log.Flags() + l.Flags()
}

// Prefix reads the prefixes.
//
//lean:ensures true
func Prefix(l *log.Logger) string {
	return log.Prefix() + l.Prefix()
}

// Set changes the prefix and reads it back: the read is a new input.
//
//lean:ensures true
func Set(l *log.Logger) bool {
	l.SetPrefix("a")
	return l.Prefix() == "a"
}

// Named counts the flags that the command line sets.
//
//lean:ensures result >= 0
func Named() int {
	return flag.NFlag()
}
