"""Rebuild and audit the degree-zero modules after the frozen v1.17.0 base."""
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
    modules = (HERE / "modules.txt").read_text().splitlines() + ["Level23HZero"]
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

    for f in sources.values():
        (OUT / f).parent.mkdir(parents=True, exist_ok=True)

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
    modules = (HERE / "modules.txt").read_text().splitlines()
    expected = ["module"] + ["public import " + m for m in modules]
    if (ROOT / "Level23HZero.lean").read_text().splitlines() != expected:
        raise SystemExit("Unexpected aggregate imports.")
    raw = subprocess.check_output(["lean", "-DwarningAsError=true", "hzero23/Inspect.lean"],
                                  env=env, cwd=ROOT, text=True)
    if sorted(raw.splitlines()) != sorted((HERE / "audit.txt").read_text().splitlines()):
        raise SystemExit("Axiom report differs from the checked list.")
    print(raw.splitlines()[-1], flush=True)
    names = {line.split()[1] for line in raw.splitlines() if line.startswith(("Level23.", "lineaB118."))}
    if len(names) != len(raw.splitlines()) - 1:
        raise SystemExit("Duplicated declaration or unexpected compiler output.")
    print(f"Distinct names in the report: {len(names)}", flush=True)
    for name, cmd in [
        ("replay", ["lean", "-DwarningAsError=true", "--run", "hzero23/Replay.lean"]),
        ("numerics", [sys.executable, "-B", "hzero23/check_h0.py"]),
    ]:
        out = subprocess.check_output(cmd, env=env, cwd=ROOT, text=True)
        if out != (HERE / (name + ".txt")).read_text():
            raise SystemExit(f"Unexpected {name} result.")
        print(out, end="", flush=True)
    parsed = subprocess.check_output(["lean", "-DwarningAsError=true", "lineaB118/Inspect.lean"],
                                     env=env, cwd=ROOT, text=True)
    if sorted(parsed.splitlines()) != sorted((ROOT / "lineaB118/audit.txt").read_text().splitlines()):
        raise SystemExit("Unexpected extraction audit or adapter parsing failure.")
    print(parsed.splitlines()[-1], flush=True)
    projected = subprocess.check_output([sys.executable, "-B", "lineaB118/gln/contract.py"],
                                        env=env, cwd=ROOT, text=True)
    if projected != (ROOT / "lineaB118/gln/contract.txt").read_text():
        raise SystemExit("Unexpected result from conditional signature check.")
    print(projected, end="", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--audit-only", action="store_true", help="use the previously built degree-zero modules")
    args = p.parse_args()
    env = compiler()
    if args.jobs < 1:
        p.error("--jobs must be positive")
    if not args.audit_only:
        rebuild(env, args.jobs)
    check(env)
