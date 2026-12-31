#!/usr/bin/env bash
# Full library check in a clean workspace, separate from Comparator.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp -R Index Cost Index.lean Cost.lean Pilot*.lean Check.lean CostCheck.lean \
  Audit.lean CostAudit.lean Smoke.lean lean-toolchain lake-manifest.json lakefile.toml "$work/"
cd "$work"
lake build Index Machines Cost
for test in Check CostCheck Smoke Audit CostAudit; do
  lake env lean "$test.lean"
done
lake build Index:shared
modules=(Index Cost)
for file in Pilot*.lean; do modules+=("${file%.lean}"); done
printf 'import %s\n' "${modules[@]}" > All.lean
lake env lean -o .lake/build/lib/lean/All.olean All.lean
count=0
while IFS= read -r file; do
  test -s ".lake/build/lib/lean/${file%.lean}.olean" || { echo "Missing object for $file" >&2; exit 1; }
  ((++count))
done < <(find Index Cost -name '*.lean'; printf '%s\n' Index.lean Cost.lean Pilot*.lean)
echo "Library modules built: $count"
lake env leanchecker -v --fresh All
mapfile -t roots < <(awk '/^#print axioms /{print $3}' Check.lean CostCheck.lean Pilot*.lean | LC_ALL=C sort -u)
echo "Distinct export roots: ${#roots[@]}"
lake env leanexport "${modules[@]}" -- "${roots[@]}" > roots.ndjson
lake check --paranoid --from-export roots.ndjson
