"""Validate the list and the dependencies printed by Audit.lean (Lean 4.24)."""
from pathlib import Path
import re
import sys
from collections import Counter

root = Path(__file__).resolve().parent
proofs = []
for f in sorted((root / "TraceComparison").glob("*.lean")):
    ns = ""
    for line in f.read_text(encoding="utf-8").splitlines():
        if line.startswith("namespace "):
            ns = line.split()[1]
        m = re.match(r"^theorem ([^ {(:]+)", line)
        if m:
            proofs.append(ns + "." + m.group(1))
expected = [s.split()[-1] for s in (root/"Audit.lean").read_text().splitlines()
            if s.startswith("#print axioms ")]
if not proofs or len(set(proofs)) != len(proofs) or expected != proofs:
    sys.exit("Mismatch between Audit.lean and source declarations")
path = Path(sys.argv[1]) if len(sys.argv)>1 else root/"axioms.txt"
permitted = {"propext", "Classical.choice", "Quot.sound"}
reports = {}
for line in path.read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
    if not m or m[1] in reports:
        sys.exit("Unexpected audit line: " + line)
    deps = set(m[2].split(", ")) if m[2] else set()
    if not deps <= permitted:
        sys.exit("Unexpected dependency: " + line)
    reports[m[1]] = tuple(sorted(deps))
if set(reports) != set(expected):
    sys.exit("Audit entries differ from the expected set of theorems")
print(f"Verified the axiom reports for {len(proofs)} theorems")
for deps, n in sorted(Counter(reports.values()).items()):
    print(n, ", ".join(deps) or "no axioms")
