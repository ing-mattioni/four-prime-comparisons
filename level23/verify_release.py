"""Reproduce the level-23 checks with Python 3.9+ after running lake build."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def check_hashes():
    seen = set()
    for line in read("SHA256SUMS").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not match:
            raise SystemExit(f"Invalid SHA256SUMS entry {line!r}")
        digest, name = match.groups()
        path = (ROOT / name).resolve()
        if path in seen or ROOT not in path.parents:
            raise SystemExit(f"Duplicate or out-of-tree file {name}")
        seen.add(path)
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"SHA-256 mismatch for {name}")
    if not seen:
        raise SystemExit("Empty SHA256SUMS")
    print(f"Verified {len(seen)} SHA-256 digests.")


def run(*command):
    print("Running", *command, flush=True)
    result = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, encoding="utf-8")
    if result.returncode:
        print(result.stdout, file=sys.stderr, end="")
        raise SystemExit(f"Command failed with exit code {result.returncode}")
    return result.stdout


def compare(output, name):
    if output != read(name):
        raise SystemExit(f"Fresh output differs from {name}")


def check_audit(output):
    names = re.findall(r"^#print axioms (\S+)$", read("Audit.lean"), re.MULTILINE)
    if not names or len(set(names)) != len(names):
        raise SystemExit("Empty or duplicate audit requests")
    reported = []
    for line in output.splitlines():
        match = re.fullmatch(r"'(.+)' depends on axioms: \[(.+)\]", line)
        if not match:
            raise SystemExit(f"Unexpected audit output {line!r}")
        name, axioms = match.groups()
        reported.append(name)
        extra = set(axioms.split(", ")) - ALLOWED
        if extra:
            raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    if reported != names:
        raise SystemExit("Audit reports do not match every request in Audit.lean in order")
    compare(output, "audit.txt")
    print(f"Verified all {len(names)} axiom reports.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-hashes", action="store_true",
                        help="development only, skip SHA256SUMS while editing files")
    args = parser.parse_args()
    if args.skip_hashes:
        print("Development mode. SHA-256 checks skipped.")
    else:
        check_hashes()
    check_audit(run("lake", "env", "lean", "Audit.lean"))
    python = (sys.executable, "-B", "-E")
    compare(run(*python, "paper/check_primes.py"), "paper/checks.txt")
    compare(run(*python, "paper/check_indices.py"), "paper/indices.txt")
    compare(run(*python, "paper/check_ideals.py"), "paper/ideals.txt")
    compare(run(*python, "paper/check_mellin.py"), "paper/mellin.txt")
    for script in ("verify_form_law.py", "verify_move.py", "verify_jacobi.py"):
        print(run(*python, script), end="")
    print("All requested checks passed.")


if __name__ == "__main__":
    try:
        main()
    except OSError as exc:
        raise SystemExit(str(exc)) from exc
