"""Specialize Artin and Tate reciprocity to the verified automorphic family, audit the resulting statements and replay in Lean."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from verify import compiler, HERE


def verify(cft, ha, family, uniform, geometric, work):
    env = compiler()
    for path in [
        geometric / "GeometricFamily.olean",
        uniform / "AutomorphicFamily.olean",
        family / "FamilyReciprocity.olean",
        family / "FamilyTransfer.olean",
        cft / "ClassTransfer.olean",
        ha / "HAProof.olean",
        ha / "ERHCompat.olean",
    ]:
        if not path.is_file():
            raise SystemExit(f"Missing verified dependency {path}")
    env["LEAN_PATH"] = os.pathsep.join([
        str(work), str(geometric), str(uniform), str(family), str(cft), str(ha), env["LEAN_PATH"]
    ])

    def run(*cmd, **kwargs):
        print("+", *cmd, flush=True)
        return subprocess.run(cmd, check=True, env=env, cwd=work, **kwargs)

    names = (HERE / "external.txt").read_text().splitlines()
    if names != ['UniversalFamily', 'TateFamily', 'ProjectiveFamily', 'FibreFamily', 'TraceFamily']:
        raise SystemExit("Incorrect final module list.")
    for name in names:
        src = HERE / (name + ".lean")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",
                     re.sub(r"/-.*?-/|--[^\n]*", "", src.read_text(), flags=re.S)):
            raise SystemExit("Unexpected declaration or tactic in " + name)
        shutil.copyfile(src, work / src.name)
        run("lean", "-DwarningAsError=true", "-o", name + ".olean", src.name)
    for name in ("AuditExternal.lean", "external.txt"):
        shutil.copyfile(HERE / name, work / name)
    audit = run("lean", "-DwarningAsError=true", "AuditExternal.lean",
                stdout=subprocess.PIPE, text=True).stdout
    if sorted(audit.splitlines()) != sorted((HERE / "audit_external.txt").read_text().splitlines()):
        raise SystemExit("Final axiom audit differs from the checked list.")
    print(audit, end="", flush=True)
    run("leanchecker", "-v", *names)
    print("Final projective family verification complete.", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--geometric", required=True, type=Path, help="directory verified by geometric121/verify_external.py")
    p.add_argument("--uniform", required=True, type=Path, help="directory verified by uniform120/verify_external.py")
    p.add_argument("--family", required=True, type=Path, help="directory verified by family119/verify_external.py")
    p.add_argument("--cft", required=True, type=Path, help="directory verified by private23/verify_cft.py")
    p.add_argument("--ha", type=Path, help="separate HeckeArtin directory if --reuse was used")
    p.add_argument("--work", type=Path, help="keep recompiled modules in a new directory")
    args = p.parse_args()
    cft = args.cft.resolve()
    family = args.family.resolve()
    uniform = args.uniform.resolve()
    geometric = args.geometric.resolve()
    ha = args.ha.resolve() if args.ha else cft
    if args.work:
        work = args.work.resolve()
        work.mkdir()
        verify(cft, ha, family, uniform, geometric, work)
    else:
        with tempfile.TemporaryDirectory(prefix="projective-family-") as temp:
            verify(cft, ha, family, uniform, geometric, Path(temp))
