#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 check_table.py
python3 check_hermite.py 120
python3 check_diagonal.py
python3 check_two.py
python3 check_direct.py
echo 'All exact checks passed.'
