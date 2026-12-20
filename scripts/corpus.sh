#!/usr/bin/env bash
# Run the corpus of popular Go modules (corpus/, item 4 of issue #255).
#
# For each module dir corpus/<name>/ (or the dirs given as arguments):
#   1. fetch module.txt (path@version) with go mod download, and copy it to a
#      scratch module;
#   2. check that contracts.patch adds or removes only Go comment lines (the
#      code of the library does not change), and apply it;
#   3. make the Lake project with go2lean init, with the Go2Lean library of
#      this checkout (lean/), and put proofs.lean in place as <pkg>_proofs.lean;
#   4. run go2lean check (gen, the build, the axiom check), run-diff and
#      needs -all, and refute on each line of probes.txt, which must give the
#      same result in Go and in Lean;
#   5. print a summary, with the share of the functions that gen translates.
#
# Build the library first (cd lean && lake build); make corpus does. The exit
# status is 1 if a module fails. Set CORPUS_WORK to keep the scratch modules
# in that directory.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)

# comment_only fails if a line that the patch adds or removes is not a Go
# comment, or if the patch changes a file that is not a .go file.
comment_only() {
	awk '
		/^diff --git / { if ($3 !~ /\.go$/) { print "not a Go file: " $3; bad = 1 } ; next }
		/^(\+\+\+|---) / { next }
		/^[+-]/ { if (substr($0, 2) !~ /^[ \t]*\/\//) { print "not a comment: " $0; bad = 1 } }
		END { exit bad }
	' "$1"
}

# One module, in its own process, so that set -e stops it at the first error.
if [ "${1:-}" = "--one" ]; then
	dir=${2%/}
	work=$3
	go2lean="$work/go2lean"
	name=$(basename "$dir")
	mod=$(tr -d '[:space:]' < "$dir/module.txt")
	echo "== $name: $mod"
	src=$(go mod download -json "$mod" | sed -n 's/^[[:space:]]*"Dir": "\(.*\)",$/\1/p')
	[ -n "$src" ] || { echo "go mod download $mod: no Dir"; false; }
	scratch="$work/$name"
	rm -rf "$scratch"
	mkdir -p "$scratch"
	cp -R "$src/." "$scratch/"
	chmod -R u+w "$scratch"

	comment_only "$dir/contracts.patch"
	(cd "$scratch" && git apply "$dir/contracts.patch")

	cd "$scratch"
	"$go2lean" init > /dev/null
	# The library of this checkout, not the one on GitHub.
	awk -v lib="$root/lean" '
		/^git = "https:\/\/github.com\/kitproj\/go2lean"$/ { print "path = \"" lib "\""; next }
		/^rev = / || /^subDir = / { next }
		{ print }
	' lakefile.toml > lakefile.toml.new
	mv lakefile.toml.new lakefile.toml
	pkg=$(go list -f '{{.Name}}' .)
	if [ -f "$dir/proofs.lean" ]; then
		cp "$dir/proofs.lean" "${pkg}_proofs.lean"
	fi

	"$go2lean" check . > check.log 2>&1 || { tail -40 check.log; false; }
	theorems=$(grep '^checked .* theorems' check.log)
	contracts=$(grep '^checked .* contracts' check.log)
	trusted=$(grep '^the proofs trust these contracts' check.log | sed 's/.*: //' || true)
	echo "   $theorems"
	echo "   $contracts"
	echo "   trusted: ${trusted:-none}"

	"$go2lean" run-diff . > diff.log 2>&1 || { tail -40 diff.log; false; }
	diffs=$(head -1 diff.log | sed 's/^[^:]*: //')
	echo "   run-diff: $diffs"

	probes=0
	probed=0
	if [ -f "$dir/probes.txt" ]; then
		while IFS= read -r line; do
			case "$line" in '' | '#'*) continue ;; esac
			probes=$((probes + 1))
			fn=${line%% *}
			arg=${line#* }
			"$go2lean" refute "$fn" "$arg" > probe.log 2>&1 || true
			leanOut=$(grep -m1 '^  Lean: ' probe.log | sed 's/^  Lean: //' || true)
			goOut=$(grep -m1 '^  Go:   ' probe.log | sed 's/^  Go:   //' || true)
			if [ -z "$leanOut" ] || [ -z "$goOut" ]; then
				echo "   probe $line: no result"
				cat probe.log
				false
			fi
			case "$leanOut" in
			*"(model only:"*)
				# The model reaches a placeholder (docs/trust.md): Lean
				# does not know that value, so there is nothing to compare.
				continue ;;
			esac
			if [ "$leanOut" != "$goOut" ]; then
				echo "   probe $line: Go and Lean differ"
				cat probe.log
				false
			fi
			probed=$((probed + 1))
		done < "$dir/probes.txt"
		echo "   probes: $probed of $probes the same in Go and Lean, $((probes - probed)) not compared (a placeholder)"
	fi

	"$go2lean" needs -all . > needs.log 2>&1 || true
	models=$(grep '^Library code with no model:' needs.log | sed 's/^Library code with no model: //' || true)
	constructs=$(grep '^Unsupported constructs:' needs.log | sed 's/^Unsupported constructs: //' || true)
	echo "   needs -all: library code with no model ${models:-0}; unsupported constructs ${constructs:-0}"

	# The translate share (item 3 of issue #255): the functions and methods
	# that gen translates, of all those in the Go files of the package.
	translated=$(grep -c '^/-- `func ' "${pkg}_gen.lean" || true)
	total=0
	for f in $(go list -f '{{join .GoFiles " "}}' .); do
		total=$((total + $(grep -c '^func ' "$f" || true)))
	done
	echo "   translated: $translated of $total functions"

	case "$diffs" in *", 0 with different results"*) result="ok" ;; *) result="FAIL (run-diff)" ;; esac
	notes="$theorems; trusted: ${trusted:-none}; run-diff: $diffs; probes: $probed of $probes the same; needs -all: no model ${models:-0}, unsupported ${constructs:-0}; translated: $translated of $total functions"
	echo "$name ($mod): $result — $notes" > "$work/$name.summary"
	[ "$result" = ok ]
	exit
fi

work=${CORPUS_WORK:-}
if [ -z "$work" ]; then
	work=$(mktemp -d)
	trap 'rm -rf "$work"' EXIT
fi
mkdir -p "$work"

go2lean="$work/go2lean"
(cd "$root" && go build -o "$go2lean" ./cmd/go2lean)

if [ $# -eq 0 ]; then
	# Only the modules: corpus/golean and corpus/goose hold the pass lists of
	# the other runners, and have no module.txt.
	set --
	for d in "$root"/corpus/*/; do
		if [ -f "$d/module.txt" ]; then set -- "$@" "$d"; fi
	done
fi

status=0
for dir in "$@"; do
	name=$(basename "${dir%/}")
	rm -f "$work/$name.summary"
	if ! "$BASH" "$0" --one "$(cd "$dir" && pwd)" "$work"; then
		status=1
		[ -f "$work/$name.summary" ] || echo "$name: FAIL" > "$work/$name.summary"
	fi
done

echo
echo "== corpus summary"
for dir in "$@"; do
	cat "$work/$(basename "${dir%/}").summary"
done
exit $status
