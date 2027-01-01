"""Reproduce the external HeckeArtin proof and its applications, in a fresh directory."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from verify import compiler, HERE, ROOT

URL = "https://math.mit.edu/~drew/erh/exports/HeckeArtin.solution.ndjson.zst"
SHA = "65330f4a561f611b2ae694fea647bb7bf1b84dab7fa06468d1b3395bf4acb100"


def audit(report):
    expected = re.findall(r"^#print axioms (\S+)$", (HERE / "HeckeArtin.lean").read_text(), re.M)
    found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", report)
    if len(set(expected)) != 10 or [n for n, _ in found] != expected:
        raise SystemExit("Missing or out-of-order axiom reports.")
    for name, axioms in found:
        if set(re.split(r",\s*", axioms)) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit("Unexpected axiom in " + name)
    if report != (HERE / "audit_ha.txt").read_text():
        raise SystemExit("Audit differs from the frozen report.")


def verify(tmp, archive):
    env = compiler()
    env["LEAN_PATH"] = str(tmp) + os.pathsep + env["LEAN_PATH"]

    def run(*cmd, **kwargs):
        print("+", *cmd, flush=True)
        return subprocess.run(cmd, check=True, env=env, cwd=tmp, **kwargs)

    for name in ("ERHCompat.lean", "ReadAll.lean"):
        shutil.copyfile(ROOT / "erh" / name, tmp / name)
    for name in ("ReplayHA.lean", "HeckeArtin.lean"):
        shutil.copyfile(HERE / name, tmp / name)
    if archive is None:
        archive = tmp / "HeckeArtin.solution.ndjson.zst"
        run("curl", "-fsSL", "--retry", "3", URL, "-o", archive)
    raw = tmp / "sol.ndjson"
    with raw.open("wb") as out:
        run("zstd", "-dc", archive, stdout=out)
    sha = hashlib.sha256()
    with raw.open("rb") as src:
        for chunk in iter(lambda: src.read(1048576), b""):
            sha.update(chunk)
    if sha.hexdigest() != SHA:
        raise SystemExit("Invalid digest for decompressed solution.")
    print("Verified", SHA, flush=True)
    for name in ("ReadAll", "ReplayHA"):
        run("lean", "-c", name + ".c", name + ".lean")
        libs = ["-lLeanExport"] if name == "ReadAll" else []
        run("leanc", "-O2", "-o", name, name + ".c", *libs)
    run("./ReadAll")
    raw.unlink()
    run("lean", "-o", "ERHCompat.olean", "ERHCompat.lean")
    run("./ReplayHA")
    result = run("lean", "-DwarningAsError=true", "-o", "HeckeArtin.olean", "HeckeArtin.lean",
                 stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="", flush=True)
    audit(result.stdout)
    for name in ("ERHCompat", "HAProof", "HeckeArtin"):
        run("leanchecker", "-v", name)
    print("External verification complete.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--export", type=Path, help="local .zst solution export")
    p.add_argument("--work", type=Path, help="keep intermediate files in a new directory")
    args = p.parse_args()
    archive = args.export.resolve() if args.export else None
    if args.work:
        work = args.work.resolve()
        work.mkdir()
        verify(work, archive)
    else:
        with tempfile.TemporaryDirectory(prefix="level23-HA-") as work:
            verify(Path(work), archive)
