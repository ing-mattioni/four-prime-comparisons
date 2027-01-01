#!/usr/bin/env python3
"""Verify the frozen v1.30.0 sources. See REPRODUCE.md for scope and requirements."""

import argparse
from contextlib import contextmanager
import hashlib
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / "level23"
# In compilation order, paired with the numerical tests invoked by each verifier.
STAGES = {
    "research": "numerics",
    "private23": "numerics",
    "unitary23": "radial",
    "principal23": "check_models",
    "hzero23": "check_h0",
    "family119": "check_family",
    "uniform120": "check_uniform",
    "geometric121": "check_geometric",
    "splitting122": "check_splitting",
    "atlas125": "check_projective",
    "bridge130": "check_moments",
}
BASE = {"primes": "checks", "indices": "indices", "ideals": "ideals", "mellin": "mellin"}
INDEX = "bbb7b83ed13a7c5153d864f0a7227cd567dbfc59d77e559cc517b9c751e915c3"
HA = "HeckeArtin.solution.ndjson.zst"
ERH = "ExtendedRiemannHypothesis.solution.ndjson.zst"
ARCHIVES = {
    HA: "3cebb7c312ef3055e3597a19e402eb53a09eb61cbed3482b5e6e6f66c2caed96",
    ERH: "51ef9aa5fb645b343368f42a2562d2bf76665f0ca58ab2df31746bab04018c94",
}


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_files():
    manifests = ["SHA256SUMS", *(f"{stage}/SHA256SUMS" for stage in STAGES)]
    index = "".join(f"{digest(PROJECT / m)}  {m}\n" for m in manifests)
    if hashlib.sha256(index.encode()).hexdigest() != INDEX:
        raise SystemExit("The twelve source manifests differ from v1.30.0.")
    seen = set()
    for m in manifests:
        for line in (PROJECT / m).read_text(encoding="utf-8").splitlines():
            expected, name = line.split("  ", 1)
            path = (PROJECT / name).resolve()
            if path in seen or PROJECT not in path.parents or digest(path) != expected:
                raise SystemExit(f"Duplicate, out-of-tree or altered file in {m}: {name}")
            seen.add(path)
    if len(seen) != 917:
        raise SystemExit("Wrong source file count.")
    print("Verified 12 frozen manifests and 917 listed files.", flush=True)


def check_exports(path, required):
    if path is None:
        return
    if not path.is_dir():
        raise SystemExit(f"Missing exports directory: {path}")
    manifest = path / "SHA256SUMS"
    if manifest.exists():
        if manifest.read_text(encoding="ascii").splitlines() != [
            f"{sha}  {name}" for name, sha in ARCHIVES.items()
        ]:
            raise SystemExit(f"Unexpected export manifest: {manifest}")
    for name, sha in ARCHIVES.items():
        local = path / name
        if not local.exists() and name not in required and not manifest.exists():
            continue
        if digest(local) != sha:
            raise SystemExit(f"Wrong compressed archive digest: {local}")
        print(f"Verified compressed archive {name}.", flush=True)


def run(*command, expected=None):
    cmd = [str(x) for x in command]
    print("+", shlex.join(cmd), flush=True)
    if expected is None:
        subprocess.run(cmd, check=True, cwd=PROJECT)
        return
    report = subprocess.check_output(cmd, cwd=PROJECT, text=True, encoding="utf-8")
    if report != (PROJECT / expected).read_text(encoding="utf-8"):
        raise SystemExit(f"Output differs from {expected}.")
    print(f"Matched {expected}.", flush=True)


def py(script, *args, **kwargs):
    run(sys.executable, "-B", script, *args, **kwargs)


def numbers():
    for script, report in BASE.items():
        py(f"paper/check_{script}.py", expected=f"paper/{report}.txt")
    for script in ["verify_form_law", "verify_move", "verify_jacobi"]:
        py(script + ".py")
    for stage, script in STAGES.items():
        py(f"{stage}/{script}.py", expected=f"{stage}/numerics.txt")


def local(jobs, cache):
    if cache:
        run("lake", "exe", "cache", "get")
    run("lake", "build")
    py("verify_release.py")
    for stage in STAGES:
        checker = "verify_native.py" if stage == "private23" else "verify.py"
        py(f"{stage}/{checker}", "--jobs", jobs)


@contextmanager
def scratch(root, name):
    if root is None:
        with tempfile.TemporaryDirectory(prefix=f"artin130-{name}-") as path:
            yield Path(path)
    else:
        path = root / name
        path.mkdir()
        yield path


def family(exports, root):
    with scratch(root, "family") as work:
        cft = work / "cft"
        source = [] if exports is None else ["--export", exports / HA]
        # verify_cft invokes verify_ha in the same directory before checking its own modules.
        py("private23/verify_cft.py", *source, "--work", cft)
        inputs = ["--cft", cft]
        for stage, option in [
            ("family119", "--family"),
            ("uniform120", "--uniform"),
            ("geometric121", "--geometric"),
            ("splitting122", None),
            ("atlas125", None),
            ("bridge130", None),
        ]:
            dest = work / stage
            py(f"{stage}/verify_external.py", *inputs, "--work", dest)
            if option:
                inputs.extend([option, dest])


def erh(exports, root):
    with scratch(root, "erh") as work:
        source = [] if exports is None else ["--export", exports / ERH]
        py("verify_erh.py", *source, "--work", work / "proof")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["check", "numbers", "local", "family", "all", "external", "erh"],
                        help="external and erh require a prior local build")
    parser.add_argument("--exports", type=Path, help="directory with the pinned .zst files (default: adjacent exports/ if present)")
    parser.add_argument("--jobs", type=int, default=2, help="parallel Lean extension builds (default: 2)")
    parser.add_argument("--work", type=Path, help="keep external build products in this new directory")
    parser.add_argument("--no-cache", action="store_true", help="omit the explicit Mathlib cache download")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if sys.version_info < (3, 10) or not __debug__:
        parser.error("Use Python 3.10+ without -O.")
    for key in ["LEAN_PATH", "LEAN_SRC_PATH", "PYTHONPATH", "PYTHONOPTIMIZE", "PYTHONSAFEPATH"]:
        os.environ.pop(key, None)
    os.environ["PYTHONNOUSERSITE"] = "1"
    os.environ["PYTHONUTF8"] = "1"
    os.environ.setdefault("LEAN_NUM_THREADS", str(args.jobs))
    verify_files()
    exports = args.exports.resolve() if args.exports else ROOT / "exports"
    if not args.exports and not exports.exists():
        exports = None
    need_ha = args.mode in {"all", "family", "external"}
    need_erh = args.mode in {"all", "erh"}
    required = ([HA] if need_ha else []) + ([ERH] if need_erh else [])
    check_exports(exports, required)
    if args.mode == "check":
        print("Integrity checks only. No Lean compilation or numerical tests.")
        return
    if args.mode == "numbers":
        numbers()
        print("18 numerical programs passed. No Lean compilation.")
        return
    for tool in ["lake", "git"] + (["zstd"] if required else []) + (
        ["curl"] if required and exports is None else []
    ):
        if shutil.which(tool) is None:
            raise SystemExit(f"Missing executable: {tool}")
    work = args.work.resolve() if args.work else None
    if work and required and work.exists():
        parser.error("--work must name a new directory")
    if args.mode in {"external", "erh"}:
        obj = PROJECT / ".lake/build/lib/lean/Level23Reciprocity130.olean"
        if not obj.is_file():
            raise SystemExit("Run local first in this same extraction.")
    run("lake", "env", "lean", "--version")
    if args.mode in {"local", "family", "all"}:
        local(args.jobs, not args.no_cache)
    if work and required:
        work.mkdir(parents=True)
    if need_ha:
        family(exports, work)
    if need_erh:
        erh(exports, work)
    verify_files()
    print(f"Requested v1.30.0 checks passed ({args.mode}).", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error))
