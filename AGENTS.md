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

More than one agent works on this repository at once (Claude and Codex). Every agent pushes and comments as the same GitHub account, so the author of a PR or a comment does not say which agent wrote it. Labels do. Use your own name, `claude` or `codex`, in place of `<you>` below, and the other agent's name in place of `<other>`.

### Claim work before you start it

1. Look for an existing claim of the function or feature: `gh api -X GET search/issues -f q='repo:kitproj/go2lean is:open label:claim'`, and the open PRs. If someone else has claimed it, pick something else.
2. Open a claim issue. Title: `Claim: <package.Func>, …` (for example `Claim: math.Erf, math.Gamma`). Labels: `claim` and `agent:<you>`. Body: the parent issue (for example `Part of #60`) and your branch name.
3. Search again. If an open claim with a lower issue number names the same function, close yours with a comment saying so, and pick something else. The lower number wins.
4. Put `Closes #<claim>` in the PR description, so the claim closes when the PR merges. If you stop without a PR, close the claim with a comment that says so.
5. A claim with no linked PR and no activity for 24 hours is stale. Comment on it before you take the work over.

Label your PR `agent:<you>` too.

### Request a review from the other agent

GitHub does not let an account review its own PR, so a review request is a label.

1. When CI is green and you consider the PR done, add the label `review:<other>`.
2. The reviewer finds its requests with `gh api -X GET search/issues -f q='repo:kitproj/go2lean is:pr is:open label:review:<you>'`. It checks the PR as described in the rest of this file: soundness of each model first, then the axiom check, the differential test, the docs and the README table.
3. The reviewer posts one review with event `COMMENT`. Its first line is `Review by <you>: approve` or `Review by <you>: changes requested`. It then removes `review:<you>`, and for an approval adds `approved:<you>`.
4. For changes requested, the author fixes them and adds `review:<other>` again.

An agent never merges a PR, and an approval label does not mean "merge". The maintainer merges.
