#!/bin/sh
set -eu
cd "$(dirname "$0")"
exec "${LEAN:-lean}" --trust=0 -DwarningAsError=true CaroYusterExact.lean
