#!/bin/bash
# In a clean directory containing Hoft.lean (and optionally IdentityAudit.lean)
set -euo pipefail
test "$#" -eq 2 || { echo 'usage: bash check.sh /full/path/to/lean /full/path/to/mathlib4-v4.37.1'; exit 2; }
LEAN="$1"; ML="$2"
test "$(cat "$ML"/lean-toolchain)" = "leanprover/lean4:v4.37.1"
[ ! -e Hoft.olean ]
printf '%s  %s\n' 02ce96363725610c9e96bb98887f0fcd3ca34e92e090ae9fe301566b411db38d Hoft.lean | sha256sum -c -
"$LEAN" --version
export LEAN_PATH="$PWD:$ML/.lake/build/lib/lean"
for p in "$ML"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d $p ]]; then LEAN_PATH="$LEAN_PATH:$p"; fi
done
printf 'LEAN_PATH=%s\n' "$LEAN_PATH"
"$LEAN" -j1 -o Hoft.olean Hoft.lean
printf 'Hoft.lean exit=0\n'
if [[ -e IdentityAudit.lean ]]; then
   "$LEAN" -j1 IdentityAudit.lean
   printf 'IdentityAudit.lean exit=0\n'
fi
