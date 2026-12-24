#!/usr/bin/env bash
set -euo pipefail
LEAN="${LEAN:-lean}"
root="$(cd -- "$(dirname -- "$0")" && pwd)"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
cp "$root/"*.lean "$root/modules.txt" "$scratch/"
cd "$scratch"
"$LEAN" --version
while IFS= read -r mod; do
 echo "BUILD $mod"
 LEAN_PATH="$scratch" "$LEAN" --trust=0 -DwarningAsError=true -j1 -M1700 -o "$mod.olean" "$mod.lean"
done < modules.txt
echo "SOURCE-ONLY REPLAY PASS"
