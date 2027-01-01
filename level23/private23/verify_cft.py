"""Rebuild the reciprocity extension, audit its constants, then replay its proofs."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "research"))
import verify_ha


def verify(work, archive, reuse=None):
    if reuse is None:
        verify_ha.verify(work, archive)
    else:
        print("Reusing previously verified HeckeArtin dependency in", reuse, flush=True)
        for obj in ("HAProof.olean", "ERHCompat.olean"):
            if not (reuse / obj).is_file():
                raise SystemExit("Missing " + obj)
    env = verify_ha.compiler()
    paths = [str(work)] + ([str(reuse)] if reuse else []) + [env["LEAN_PATH"]]
    env["LEAN_PATH"] = os.pathsep.join(paths)

    def run(*cmd, **kwargs):
        print("+", *cmd, flush=True)
        return subprocess.run(cmd, check=True, env=env, cwd=work, **kwargs)

    names = (HERE / "cft.txt").read_text().splitlines()
    if not names or len(names) != len(set(names)):
        raise SystemExit("Missing or repeated module.")
    for name in names:
        src = HERE / (name + ".lean")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",
                     re.sub(r"/-.*?-/|--[^\n]*", "", src.read_text(), flags=re.S)):
            raise SystemExit("Unexpected declaration or tactic in " + name)
        shutil.copyfile(src, work / src.name)
        run("lean", "-DwarningAsError=true", "-o", name + ".olean", src.name)
    for name in ("Audit.lean", "cft.txt"):
        shutil.copyfile(HERE / name, work / name)
    audit = run("lean", "-DwarningAsError=true", "Audit.lean",
                stdout=subprocess.PIPE, text=True).stdout
    if sorted(audit.splitlines()) != sorted((HERE / "audit_cft.txt").read_text().splitlines()):
        raise SystemExit("Axiom report differs from the checked list.")
    print(audit[audit.index("Verified "):], end="", flush=True)
    run("leanchecker", "-v", *names)
    print("CFT verification complete.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    source = p.add_mutually_exclusive_group()
    source.add_argument("--export", type=Path, help="HeckeArtin.solution.ndjson.zst")
    source.add_argument("--reuse", type=Path, help="existing verified directory from research/verify_ha.py")
    p.add_argument("--work", type=Path, help="keep intermediate objects in a new directory")
    args = p.parse_args()
    archive = args.export.resolve() if args.export else None
    cache = args.reuse.resolve() if args.reuse else None
    if args.work:
        work = args.work.resolve()
        work.mkdir()
        verify(work, archive, cache)
    else:
        with tempfile.TemporaryDirectory(prefix="level23-reciprocity-") as work:
            verify(Path(work), archive, cache)
