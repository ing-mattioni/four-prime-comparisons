#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
for part in mixed cubic dihedral models
do
    echo "=== check_$part.py ==="
    python3 "check_$part.py"
done > "$tmp"
diff -u checks.txt "$tmp"
cat "$tmp"
echo "All four outputs agree with checks.txt."
