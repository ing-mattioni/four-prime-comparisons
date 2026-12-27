#!/bin/sh
set -eu
export PYTHONHASHSEED=0
for check in check_realization check_spectrum check_fields check_marginal check_joint check_23 check_cubic check_distance distance23 check_outliers; do
    printf '\n== %s.py ==\n' "$check"
    if [ "$check" = check_spectrum ]; then
        python3 "$check.py" 96
    else
        python3 "$check.py"
    fi
done
printf '\nAll finite checks passed.\n'
