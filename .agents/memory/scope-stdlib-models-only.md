---
name: scope-stdlib-models-only
description: Superseded 2026-12-19 by the Claude/Codex split in AGENTS.md; Claude works on Core language, Errors, Functions as values, Concurrency, Multi-package programs and Tooling, not on stdlib
metadata:
  type: project
---

Until 2026-12-19, agents worked only on standard library models plus the #62 shared-memory steps (Alex, 2026-12-09).

Since 2026-12-19 (#260, AGENTS.md "Claude and Codex"), the README table areas are split: Codex owns Pointers and shared state, and Standard library; Claude owns Core language, Errors, Functions as values, Concurrency, Multi-package programs, and Tooling. Claim an issue (`Claim: …`, labels `claim` and `agent:<you>`) before work, and only a release PR changes `version` in `lean/lakefile.toml`.

**Why:** the stdlib-only rule from 2026-12-09 was stale; the daily run on 2026-12-21 found that AGENTS.md on main had replaced it.

**How to apply:** follow AGENTS.md and the order in PLAN.md section 0. If this file and AGENTS.md disagree, AGENTS.md wins.
