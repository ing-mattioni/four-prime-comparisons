#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .lake
run_lake() {
  if [ -n "${PACKAGE_OVERRIDES:-}" ]; then
    lake --packages="$PACKAGE_OVERRIDES" "$@"
  else
    lake "$@"
  fi
}
if [ "${SKIP_CACHE:-0}" != 1 ]; then
  # The first run downloads only the Mathlib imports of this project and their dependencies.
  # shellcheck disable=SC2046
  run_lake exe cache get $(cat mathlib-imports.txt)
fi
run_lake build
run_lake env lean -DwarningAsError=true Audit.lean > .lake/audit-current.txt
python3 check_audit.py .lake/audit-current.txt
