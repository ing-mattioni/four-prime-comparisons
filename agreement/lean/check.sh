#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
for proof in Trace.lean Quadrant.lean Companion.lean Characters.lean
do
  echo "Checking $proof"
  lean -DwarningAsError=true "$proof"
done
