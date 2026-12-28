"""Run with lake env python3 verify.py after fetching Mathlib's compiled dependencies."""
import os
import re
import sys
import subprocess as sp
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

os.chdir(Path(__file__).resolve().parent)
def run(*cmd, env=None):
    p = sp.run(cmd, encoding="utf-8", stderr=sp.STDOUT, stdout=sp.PIPE, env=env)
    if p.returncode:
        print(p.stdout, flush=True)
        sys.exit(p.returncode)
    return p.stdout

print(run("lean", "--version").strip(), flush=True)
src = sorted(Path("Isolated").glob("*.lean")) + [Path("Isolated.lean")]
modules = {".".join(p.with_suffix("").parts): p for p in src}
deps = {m: set(re.findall(r"^import (Isolated(?:\.\w+)*)\s*$", p.read_text(), re.M))
        for m, p in modules.items()}
expected = []
for p in src:
    namespace = []
    for line in p.read_text().splitlines():
        if line.startswith("namespace "):
            namespace.append(line.split()[1])
        if line.startswith("end ") and namespace and line.split()[1] == namespace[-1]:
            namespace.pop()
        match = re.match(r"^(?:@\[.*?\]\s+)?(?:theorem|lemma)\s+([^\s({:]+)", line)
        if match:
            expected.append(".".join(namespace + [match[1]]))

registered = re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(), re.M)
if expected != registered or not expected:
    sys.exit("Audit.lean is out of sync with the public theorems.")

with TemporaryDirectory() as tmp:
    path = Path(tmp).resolve()
    (path / "Isolated").mkdir()
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(path), env.get("LEAN_PATH", "")])
    flags = ["lean", "-j2", "-DwarningAsError=true"]
    def compile_module(m):
        p = modules[m]
        return run(*flags, "-o", str(path / p.with_suffix(".olean")), str(p), env=env)
    done = set()
    with ThreadPoolExecutor(max_workers=3) as pool:
        while len(done) < len(modules):
            ready = sorted(m for m in modules if m not in done and deps[m] <= done)
            if not ready:
                sys.exit("Missing or circular import.")
            for m, out in zip(ready, pool.map(compile_module, ready)):
                if out.strip():
                    print(out)
                print("OK", m, flush=True)
                done.add(m)
    run(*flags, "Examples.lean", env=env)
    print("OK Examples.lean", flush=True)
    audit = run(*flags, "Audit.lean", env=env)

matches = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", audit)
if sorted(m for m, _ in matches) != sorted(registered):
    print(audit)
    sys.exit("Missing or unexpected audit entry.")
axioms = {s.strip() for _, a in matches for s in a.split(",") if s.strip()}
if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
    sys.exit("Unexpected axioms: " + repr(axioms))
print(audit.strip())
print("PASS:", len(registered), "public theorems. Axiom union:", ", ".join(sorted(axioms)))
