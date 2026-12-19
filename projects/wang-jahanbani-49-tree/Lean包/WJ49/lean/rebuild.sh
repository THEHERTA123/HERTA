#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
deps=$(python3 -c 'import os; print(os.pathsep.join(os.path.abspath(x) for x in os.environ.get("LEAN_PATH","").split(os.pathsep) if x))')
tmp=$(mktemp -d)
cp "$here"/*.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$PWD:$deps"
lean --version
for x in WJ49Sound WJ49Real WJ49Structure WJ49Relabel WJ49NativeTree WJ49Native WJ49Arms WJ49Present Arm{0..46} WJ49ArmsComplete WJ49All WJ49Path; do
    lean -j1 -s 65536 -o "$x.olean" "$x.lean"
done
echo "新编译目录 $PWD"
