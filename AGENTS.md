# Notes for agents working on go2lean

- Build and test with `make test`. `lake build` alone passes with a `sorry`; the axiom check in `make test` catches it. [CONTRIBUTING.md](CONTRIBUTING.md) describes the layout.
- An unsound translation comes first: file an issue and fix it before other work.
- Keep the README progress table ("What it supports, and what is left") honest, in the same PR: when you add support, when you open or close an issue it links, or when a percentage no longer matches the code. Don't round up. Review the whole table at each release.
- [docs/agents.md](docs/agents.md) is for agents that *use* go2lean, not for work on it.

## Claude and Codex

Both work here at once, as the same GitHub account, so label issues and PRs `agent:claude` or `agent:codex`.

| Agent | Areas of the README table |
|---|---|
| Codex | Pointers and shared state, Standard library |
| Claude | Core language, Errors, Functions as values, Concurrency, Multi-package programs, Tooling |

1. **Work in your areas**, in the order of "What to work on next" at the top of [PLAN.md](PLAN.md). The MVP bar (#255) is one of its steps. If a change needs the other agent's area, say so on their claim, or open a claim for them. An unsound translation is fixed first by the owner of its area, whoever finds it.
2. **Claim first.** Check the open claims (`gh api -X GET search/issues -f q='repo:kitproj/go2lean is:issue is:open label:claim'`) and PRs, then open `Claim: <what>` with the labels `claim` and `agent:<you>`. A lower-numbered claim for the same work wins.
3. **Land when green.** Label the PR `agent:<you>`, put `Closes #<claim>` in it, and squash-merge it once `make test` and CI pass. No review.
4. **Let go.** If you stop without a PR, close the claim with a comment.
5. **Only a release changes `version`** in `lean/lakefile.toml`: its own PR that sets it to the tag without the `v`. Tag the merge commit.
