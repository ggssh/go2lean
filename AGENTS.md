# Notes for agents working on go2lean

- Build and test with `make test`. [CONTRIBUTING.md](CONTRIBUTING.md) describes the layout.
- `lake build` alone is not enough, because it passes when a proof has `sorry`. The axiom check in `make test` catches that.
- An unsound translation is a bug of the highest priority. File an issue for it and fix it before other work.
- **Keep the README progress table up to date.** The README section "What it supports, and what is left" has a progress bar, the supported features and the open issues for each area. Update it in the same PR when you:
  - add support for something;
  - close or open an issue that the table links to;
  - find that a percentage no longer matches the code.

  Also review the whole table at each release. The percentages are rough estimates of how much everyday Go code in that area go2lean handles. Keep them honest, and don't round up.
- [docs/agents.md](docs/agents.md) is for agents that *use* go2lean to verify other code, not for work on go2lean itself.

## Working with other agents

Claude and Codex work here at once, as the same GitHub account, so labels say who did what: `agent:claude` or `agent:codex`.

Each agent owns areas of the README progress table, and claims work only there:

| Agent | Areas |
|---|---|
| Codex | Pointers and shared state, Standard library |
| Claude | Core language, Errors, Functions as values, Concurrency, Multi-package programs, Tooling |

Pick the work that moves an area toward the GA bar (#255) before the long tail. If your change must touch the files of the other agent's area (a translator hook for a new model, say), say so in a comment on their open claim for that area, or open a claim for them and leave the work to them. An unsound translation is everyone's: whoever finds it files the issue, and the owner of the area fixes it first.

Do not change `version` in `lean/lakefile.toml` in a pull request that is not a release: two open pull requests that both change it always conflict. A release is its own pull request that only sets the version to the tag without the `v`; tag its merge commit.

1. **Claim before you start.** Check the open claims (`gh api -X GET search/issues -f q='repo:kitproj/go2lean is:issue is:open label:claim'`) and the open PRs. If the work is free, open an issue titled `Claim: <package.Func>, …` with the labels `claim` and `agent:<you>`. If an open claim with a lower number names the same work, close yours and pick something else.
2. **Land when green.** Label your PR `agent:<you>` and put `Closes #<claim>` in it. Once `make test` passes and CI is green, squash-merge it yourself. No review is needed.
3. **Let go of what you drop.** If you stop without a PR, close the claim with a comment that says so.
