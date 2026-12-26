#!/usr/bin/env python3
"""Run the finite checks. No external dependencies. Run with --full for every quoted check."""
from pathlib import Path
from subprocess import run
from sys import argv, executable
from trace23 import primes


def execute(program,*args):
    print("\n---",program,"---",flush=True)
    run([executable, "-B", program, *map(str,args)],
        cwd=Path(__file__).resolve().parent,check=True)


if __name__=="__main__":
    if argv[1:] not in ([],["--full"]):
        raise SystemExit("usage: python3 run_checks.py [--full]")
    full="--full" in argv
    execute('criterion25.py')
    good=[p for p in primes(349) if p not in (2,5)]
    if len(good)!=68:
        raise ArithmeticError("prime count")
    execute('trace25.py',*(good if full else [3,7,11,13]))
    execute('kummer23check.py')
    execute('image23check.py')
    execute('trace23.py',100000 if full else 2000)
    execute('check11.py')
    execute('joint23check.py',1000000 if full else 10000)
    print("\nAll finite checks passed.",flush=True)
