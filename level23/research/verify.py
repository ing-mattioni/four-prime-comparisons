"""Rebuild and audit the research modules after the frozen v1.9.0 base."""
from pathlib import Path
import argparse
import concurrent.futures as cf
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUT = ROOT / ".lake/build/lib/lean"


def compiler():
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                     cwd=ROOT, text=True).strip()
    prefix = subprocess.check_output(["lake", "env", "lean", "--print-prefix"],
                                     cwd=ROOT, text=True).strip()
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str((ROOT / x).resolve()) for x in search.split(os.pathsep) if x)
    env["PATH"] = str(Path(prefix) / "bin") + os.pathsep + env["PATH"]
    env["LEAN_NUM_THREADS"] = "1"
    if "version 4.35.0," not in subprocess.check_output(
            ["lean", "--version"], env=env, cwd=ROOT, text=True):
        raise SystemExit("Lean 4.35.0 required.")
    return env


def rebuild(env, jobs):
    modules = (HERE / "modules.txt").read_text().splitlines() + ["Level23Research"]
    if len(set(modules)) != len(modules):
        raise SystemExit("Duplicate module.")
    sources = {m: Path(m.replace(".", "/") + ".lean") for m in modules}
    pending = {}
    for m, f in sources.items():
        src = (ROOT / f).read_text()
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", re.sub(
                r"/-.*?-/|--[^\n]*", "", src, flags=re.S)):
            raise SystemExit(f"Unexpected declaration or tactic in {m}.")
        pending[m] = set(re.findall(r"^(?:public )?import (\S+)", src, re.M)) & sources.keys()

    def compile_one(m):
        f = sources[m]
        subprocess.run(["lean", "-DwarningAsError=true", "-o",
                        OUT / f.with_suffix(".olean"), f], check=True, env=env, cwd=ROOT)
        print("Compiled", m, flush=True)

    done = set()
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        while pending or running:
            for m in list(pending):
                if len(running) >= jobs:
                    break
                if pending[m] <= done:
                    running[pool.submit(compile_one, m)] = m
                    del pending[m]
            if not running:
                raise SystemExit("Cycle in research imports.")
            for task in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
                task.result()
                done.add(running.pop(task))


def check(env):
    raw = subprocess.check_output(["lean", "research/Inspect.lean"], env=env, cwd=ROOT, text=True)
    if sorted(raw.splitlines()) != sorted((HERE / "audit.txt").read_text().splitlines()):
        raise SystemExit("Axiom report differs from the checked list.")
    print(raw.splitlines()[-1], flush=True)
    raw = subprocess.check_output([sys.executable, "-B", "research/numerics.py"], cwd=ROOT, text=True)
    if raw != (HERE / "numerics.txt").read_text():
        raise SystemExit("Numerical report mismatch.")
    print(raw, end="")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--audit-only", action="store_true", help="use the previously built research modules")
    args = p.parse_args()
    env = compiler()
    if not args.audit_only:
        rebuild(env, args.jobs)
    check(env)
