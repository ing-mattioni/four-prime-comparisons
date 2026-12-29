"""Reconstruct the external ERH dependency and check the level-23 application."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "erh"
URL = "https://math.mit.edu/~drew/erh/exports/ExtendedRiemannHypothesis.solution.ndjson.zst"
SHA = "496f3f5c8d6c1e6eabbbbdccc66b1eeece90d519477a00db25fe74515adb46ea"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def audit(text):
    expected = re.findall(r"^#print axioms (\S+)$", (SRC / "Full.lean").read_text(), re.M)
    found = []
    for line in text.splitlines():
        match = re.fullmatch(r"'(.+)' depends on axioms: \[(.+)\]", line)
        if not match or not set(match[2].split(", ")) <= STANDARD:
            raise SystemExit("Unexpected audit output " + line)
        found.append(match[1])
    if len(set(found)) != 6 or found != expected:
        raise SystemExit("The six expected axiom reports must appear once each, in order.")
    if text != (SRC / "audit.txt").read_text():
        raise SystemExit("Output differs from erh/audit.txt.")


def lake(*args):
    return subprocess.check_output(["lake", "env", *args], cwd=ROOT, text=True).strip()


def verify(tmp, archive):
    prefix = Path(lake("lean", "--print-prefix"))
    paths = [str((ROOT / p).resolve()) for p in lake("printenv", "LEAN_PATH").split(os.pathsep) if p]
    env = os.environ.copy()
    env["PATH"] = str(prefix / "bin") + os.pathsep + env["PATH"]
    env["LEAN_PATH"] = os.pathsep.join([str(tmp), *paths])
    env["LEAN_NUM_THREADS"] = "2"

    def run(*cmd, **kwargs):
        print("+", *cmd, flush=True)
        return subprocess.run(cmd, cwd=tmp, env=env, check=True, **kwargs)

    if "version 4.35.0," not in run("lean", "--version", capture_output=True, text=True).stdout:
        raise SystemExit("Use the pinned Lean 4.35.0 toolchain.")
    for name in ("ERHCompat", "ReadAll", "Replay", "Full"):
        shutil.copyfile(SRC / (name + ".lean"), tmp / (name + ".lean"))
    if archive is None:
        archive = tmp / "sol.zst"
        run("curl", "--fail", "--location", "--silent", "--show-error", "--retry", "3",
            URL, "-o", archive)
    raw = tmp / "sol.ndjson"
    with raw.open("wb") as out:
        run("zstd", "-dc", archive, stdout=out)
    sha = hashlib.sha256()
    with raw.open("rb") as src:
        for chunk in iter(lambda: src.read(1048576), b""):
            sha.update(chunk)
    if sha.hexdigest() != SHA:
        raise SystemExit("Incorrect digest of the decompressed ERH solution.")
    print("Verified MIT export", SHA, flush=True)
    for name in ("ReadAll", "Replay"):
        run("lean", "-c", name + ".c", name + ".lean")
        libs = ["-lLeanExport"] if name == "ReadAll" else []
        run("leanc", "-O2", "-o", name, name + ".c", *libs)
    run("./ReadAll")
    raw.unlink()
    run("lean", "-o", "ERHCompat.olean", "ERHCompat.lean")
    run("./Replay")
    with (tmp / "audit.txt").open("w") as out:
        run("lean", "-o", "Full.olean", "Full.lean", stdout=out)
    text = (tmp / "audit.txt").read_text()
    print(text, end="", flush=True)
    audit(text)
    for module in ("ERHCompat", "ERHProof", "Full"):
        run("leanchecker", "-v", module)
    print("Verified the replayed theorem and five level-23 applications.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="local copy of the compressed MIT solution")
    parser.add_argument("--work", type=Path, help="keep intermediates in this new directory")
    args = parser.parse_args()
    archive = args.export.resolve() if args.export else None
    if args.work:
        work = args.work.resolve()
        work.mkdir()
        verify(work, archive)
    else:
        with tempfile.TemporaryDirectory(prefix="level23-") as work:
            verify(Path(work), archive)
