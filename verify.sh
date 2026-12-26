#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for mod in Table Game Routes Bounds Results; do
  echo "Checking $mod"
  if grep -nwE 'sorry|admit|axiom|native_decide|unsafe|extern|implemented_by' "$mod.lean"; then exit 1; fi
  lean -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean" | tee "$tmp/$mod.log"
  leanchecker -v "$mod"
done
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$tmp/Results.log")" = 3
echo 'Kernel replay OK'
