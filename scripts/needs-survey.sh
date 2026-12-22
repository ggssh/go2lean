#!/usr/bin/env bash
# The baseline of the needs loop: run `go2lean needs -all ./...` on the 25
# pinned survey modules (the list and the preparation are the ones of
# "Reproducing the survey" in cmd/stdinventory/USAGE.md) and rank the gaps.
#
# The modules are only a demand signal for the translator and the standard
# library models; GA is standard-library only, and nothing is proved about them.
#
# Usage, from anywhere in the checkout:
#   scripts/needs-survey.sh [OUT_DIR]       (default OUT_DIR: needs-survey.out/)
#
# Needs go (the module cache is filled with go mod download, so it needs the
# network the first time), jq, and the toolchain go1.24.11 (GOTOOLCHAIN).
# Set NEEDS_WORK to keep the prepared modules in that directory.
#
# Writes to OUT_DIR:
#   raw/<module>.json  `go2lean needs -json -all ./...` of the module
#   raw/<module>.txt   the same run as text
#   raw/<module>.err   stderr of the two runs (a module that fails to load)
#   places.tsv         owner, class, kind, reason, module, place: one row for
#                      each unsupported place and each place of a library call
#                      with no model
#   summary.tsv        owner, class, kind, places, modules, module list, reason
#   failures.tsv       the modules for which needs did not give a result
#
# Owners: `translator` is an unsupported construct (class `unsupported`,
# including the shared-memory rules); `library` is a function or type of the
# standard library with no model (class `no-model`), which belongs to the
# Codex agent. `third-party` is a type of another module (class
# `other-module`) and `contract` is a loop or a function that needs a contract
# comment (class `contract`): they are listed, but they are not gaps of the
# translator or of the library. An `internal error` of go2lean is a bug of the
# translator (class `internal-error`, owner `translator`).
# `kind` is the reason with the names that change from place to place taken
# out (`the variable n` is `the variable <v>`, `(line 53)` is `(line N)`, `zero value of T` is `zero value of <type>`), so
# that the places of one gap add up; `reason` in places.tsv is the exact text.
# Rank the gaps by `modules` first, then by `places`.
#
# Determinism: the output is sorted (LC_ALL=C) and does not depend on the order
# of the modules. go2lean needs itself was not the same from run to run on cobra
# and urfave/cli (PLAN.md 8.x, issue #101); that is fixed (PLAN 8.35), but
# compare two runs (diff -r) before you trust a small change in these modules.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
out=${1:-$root/needs-survey.out}
export GOTOOLCHAIN=go1.24.11 GOMAXPROCS=2 GOWORK=off LC_ALL=C

command -v jq >/dev/null || { echo "needs-survey: jq is required" >&2; exit 2; }

work=${NEEDS_WORK:-$(mktemp -d)}
mkdir -p "$work"
[ -n "${NEEDS_WORK:-}" ] || trap 'chmod -R u+w "$work" 2>/dev/null; rm -rf "$work"' EXIT
rm -rf "$out"
mkdir -p "$out/raw"
out=$(cd "$out" && pwd)

(cd "$root" && go build -o "$work/go2lean" ./cmd/go2lean)

modules='github.com/BurntSushi/toml@v1.6.0
github.com/Masterminds/semver/v3@v3.5.0
github.com/armon/go-radix@v1.0.0
github.com/blang/semver/v4@v4.0.0
github.com/cespare/xxhash/v2@v2.3.0
github.com/dustin/go-humanize@v1.1.0
github.com/emirpasic/gods@v1.18.1
github.com/go-chi/chi/v5@v5.5.0
github.com/google/btree@v1.1.3
github.com/google/uuid@v1.6.0
github.com/gorilla/mux@v1.8.1
github.com/hashicorp/golang-lru/v2@v2.0.7
github.com/joho/godotenv@v1.5.1
github.com/kelseyhightower/envconfig@v1.4.0
github.com/mitchellh/mapstructure@v1.5.0
github.com/olekukonko/tablewriter@v1.1.5
github.com/pelletier/go-toml/v2@v2.4.3
github.com/pkg/errors@v0.9.1
github.com/sirupsen/logrus@v1.10.2
github.com/spf13/cobra@v1.10.2
github.com/spf13/pflag@v1.1.0
github.com/tidwall/btree@v1.8.2
github.com/tidwall/gjson@v1.21.3
github.com/urfave/cli/v2@v2.27.7
gopkg.in/yaml.v3@v3.0.1'

: > "$out/failures.tsv"
: > "$out/places.raw"
for mod in $(printf '%s\n' "$modules" | sort); do
	name=${mod%@*}
	file=$(printf '%s' "$name" | tr '/' '_')
	if ! go mod download -json "$mod" > "$work/module.json" 2> "$out/raw/$file.err"; then
		printf '%s\tgo mod download failed\n' "$name" >> "$out/failures.tsv"
		continue
	fi
	dir=$(sed -n 's/^[[:space:]]*"Dir": "\(.*\)",$/\1/p' "$work/module.json")
	if [ ! -d "$dir" ]; then
		printf '%s\tno module directory\n' "$name" >> "$out/failures.tsv"
		continue
	fi
	case "$mod" in
	github.com/pkg/errors@*)
		# no go.mod: add one to a temporary copy
		rm -rf "$work/errors"
		cp -R "$dir" "$work/errors"
		dir=$work/errors
		chmod u+w "$dir"
		printf 'module github.com/pkg/errors\n\ngo 1.24\n' > "$dir/go.mod"
		;;
	gopkg.in/yaml.v3@*)
		# the tests need a checksum for gopkg.in/check.v1
		rm -rf "$work/yaml"
		cp -R "$dir" "$work/yaml"
		dir=$work/yaml
		chmod u+w "$dir" "$dir/go.mod"
		(cd "$dir" && go mod download gopkg.in/check.v1) >> "$out/raw/$file.err" 2>&1
		;;
	esac
	rc=0
	(cd "$dir" && "$work/go2lean" needs -json -all ./... > "$out/raw/$file.json" 2>> "$out/raw/$file.err") || rc=$?
	(cd "$dir" && "$work/go2lean" needs -all ./... > "$out/raw/$file.txt" 2>> "$out/raw/$file.err") || true
	if [ "$rc" -ne 0 ] || ! jq -e . "$out/raw/$file.json" >/dev/null 2>&1; then
		printf '%s\tgo2lean needs failed (exit %s), see raw/%s.err\n' "$name" "$rc" "$file" >> "$out/failures.tsv"
		continue
	fi
	jq -r --arg mod "$name" '
		def kind: gsub("\\(line [0-9]+\\)"; "(line N)") | gsub("the variable [A-Za-z_][A-Za-z_0-9]*"; "the variable <v>")
			| sub("^zero value of .*"; "zero value of <type>") | sub("^type struct\\{.+\\}.*"; "type struct{<fields>}");
		( .unsupported[]? | . as $u | $u.positions[]? |
			["translator", "unsupported", ($u.name | kind), $u.name, $mod, .] ),
		( .models[]? | . as $m | $m.positions[]? |
			["library", "no-model", $m.name, $m.name, $mod, .] ),
		( .otherModules[]? | . as $m | $m.positions[]? |
			["third-party", "other-module", $m.name, $m.name, $mod, .] ),
		( .other[]? |
			if (.message | startswith("internal error")) then
				["translator", "internal-error", .message, .message, $mod, .position]
			else
				["contract", "contract", .message, .message, $mod, .position]
			end )
		| @tsv' "$out/raw/$file.json" >> "$out/places.raw"
done

{
	printf 'owner\tclass\tkind\treason\tmodule\tplace\n'
	sort -u "$out/places.raw"
} > "$out/places.tsv"
rm "$out/places.raw"
sort -o "$out/failures.tsv" "$out/failures.tsv"

# one row for each gap: modules first, then places, then the text
{
	printf 'owner\tclass\tkind\tplaces\tmodules\tmodule list\n'
	awk -F'\t' 'NR > 1 {
		k = $1 "\t" $2 "\t" $3
		places[k]++
		if (!((k SUBSEP $5) in seen)) { seen[k, $5] = 1; mods[k]++; list[k] = list[k] (list[k] == "" ? "" : ",") $5 }
	}
	END { for (k in places) printf "%s\t%d\t%d\t%s\n", k, places[k], mods[k], list[k] }' "$out/places.tsv" |
		sort -t "$(printf '\t')" -k1,1 -k5,5nr -k4,4nr -k3,3 -s
} > "$out/summary.tsv"

echo "needs-survey: $(grep -c . "$out/failures.tsv" || true) module(s) failed; results in $out"
awk -F'\t' 'NR > 1 { p[$1]+=$4 } END { for (o in p) printf "  %s: %d places\n", o, p[o] }' "$out/summary.tsv" | sort
