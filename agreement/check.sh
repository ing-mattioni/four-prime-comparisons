#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 verify.py
python3 check_solvable.py
python3 check_companion.py
