#!/usr/bin/env bash
# Diagnostic only. Use after building both libraries. Requires Python 3.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp verification/{comparator.json,Challenge.lean.in,Solution.lean.in} "$work/"
for mod in Challenge Solution; do cp "$work/$mod.lean.in" "$work/$mod.lean"; done
mapfile -t roots < <(python3 -c 'import json
with open("verification/comparator.json") as f:
    spec = json.load(f)
for k in ["theorem_names", "definition_names"]:
    for n in spec[k]: print(n)')
# Include the primitives required by Lake 4.37.1 for precomputed exports.
roots+=(Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
        Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList
        Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
        semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind)
export LEAN_PATH="$work:${LEAN_PATH:-}"
make_export() {
  lake env lean --root="$work" -o "$work/$1.olean" "$work/$1.lean"
  lake env leanexport "$1" -- "${roots[@]}" > "$work/$1.ndjson"
}
compare_exports() {
  lake comparator --config "$work/comparator.json" \
    --challenge-from-export "$work/Challenge.ndjson" --solution-from-export "$work/Solution.ndjson"
}
make_export Solution
make_export Challenge
compare_exports
python3 - "$work/Challenge.lean" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
s = p.read_text()
needle = '¬ AtLeast (b+1)'
assert s.count(needle) == 1
p.write_text(s.replace(needle, '¬ AtLeast (b+2)'))
PY
make_export Challenge
if compare_exports > "$work/control.log" 2>&1; then
  echo 'Comparator unexpectedly accepted the altered bound' >&2
  exit 1
fi
cat "$work/control.log"
grep -Fq "Const does not match between challenge and target 'Cost.Syntax.Formula.eval._f'" "$work/control.log"
echo 'Negative control passed.'
