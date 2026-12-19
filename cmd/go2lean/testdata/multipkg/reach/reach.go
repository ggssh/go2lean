// Package reach has no contracts and a function that has no model. A
// package that imports it translates what it reaches (issue #355).
package reach

import "os/exec"

// Helper has no model: os/exec.Cmd.Run is not modelled. Nothing uses it.
func Helper() error { return exec.Command("true").Run() }

// Double is 2x.
func Double(x int) int { return x * 2 }

// Bad calls Helper, so it is left out too.
func Bad() error { return Helper() }
