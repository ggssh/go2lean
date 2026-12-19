---
name: work-and-release-go2lean-issue
description: Work through ready go2lean issues in a four-hour run. Size issues, merge their pull requests, and publish tagged releases. Use for a scheduled or manual go2lean issue run.
---

Work on ready issues in `kitproj/go2lean`, one at a time. Publish a release for each merged fix before you start the next issue.

## Run time

- At the start of the run, record the UTC deadline in the session. Set it to four hours after the start time. Keep the same deadline when the session resumes or moves to a worktree. The four hours include checks, reviews, approvals, and release waits.
- Check the time before you select an issue, start a build or test, push, enable auto-merge, tag, or wait. Check it again when you resume. Start a new issue only if you estimate that the remaining time is sufficient to implement, test, merge, and release it. Set event waits to expire by the deadline. If a wait cannot end by then, record what is pending and end the run.
- At the deadline, stop work and record the current state for the next run. A merge or release that GitHub already accepted can continue. Include its link and mark its status as pending if you have yet to verify it.

## Issue and release cycle

1. Read `AGENTS.md` and the project memory. Triage open issues for scope, dependencies, and work in progress. Size issues in the approved scope with the existing labels, from smallest to largest: `size:xs`, `size:s`, `size:m`, `size:l`, and `size:xl`. Keep one size label per issue. Estimate the implementation and tests. Follow the project rule for unsound translations and the approved order for the shared-memory work.
2. Find pull requests from previous runs by the `<!-- daily-smallest-issue -->` marker in their bodies. Finish an open pull request or a merged pull request whose planned release is still pending before you select another issue. If another session is doing that work, report its status and end the run. Otherwise, select the smallest ready issue. If two issues have the same size, select the one with the earliest creation date. Skip issues with unresolved dependencies, active sessions, or open pull requests. If no ready issue fits the time left, end the run.
3. Read the issue, its comments, and the applicable project documentation. Use a dedicated worktree. Review the full README progress table and update it where required. Plan the next release from the remote tags. Do not change the version in `lean/lakefile.toml` in this pull request (see `AGENTS.md`). Run `make test`. Open a pull request with the issue's closing reference, the planned tag, the test results, and the workflow marker.
4. Follow the repository merge rules. Check conflict risk before you enable squash auto-merge. Follow the required checks and reviews. Fix failures that the change caused and address review comments. If GitHub requires Alex's approval, ask Alex to approve on the pull request. Confirm that the pull request merged.
5. Open a release pull request that only sets the version in `lean/lakefile.toml` to the planned tag without the `v`, and merge it. Fetch the default branch and tags. Use the release pull request's merge commit. Verify that it is on the default branch and that its Lean library version matches the planned tag. If that tag already points to the merge commit, check its release. If it points to a different commit, resolve the version conflict through a pull request before tagging. If the tag does not exist, push the new `v` tag for the verified commit. Follow the Release workflow and verify that GitHub published the release. If a required step is blocked, record what is needed to continue.
6. After you verify the release, record the issue, pull request, and release links. Refresh the ready list and repeat the cycle if time permits. At the end of the run, report completed releases and unfinished work, including its current state and next action.
