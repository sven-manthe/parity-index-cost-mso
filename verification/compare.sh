#!/usr/bin/env bash
# Make a clean workspace even when the ordinary library was built in place.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp -R Index Index.lean Cost Cost.lean Pilot*.lean lean-toolchain lake-manifest.json lakefile.toml "$work/"
cp verification/Challenge.lean.in "$work/Challenge.lean"
cp verification/Solution.lean.in "$work/Solution.lean"
cp verification/comparator.json "$work/"
cd "$work"
printf '\n[[lean_lib]]\nname = "Challenge"\n\n[[lean_lib]]\nname = "Solution"\n' >> lakefile.toml
lake comparator --paranoid
