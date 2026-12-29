"""Verifica congiunta dei moduli locali nella directory level23 già compilata."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path.cwd()
script = Path(__file__).resolve().with_name("CheckProject.lean")
modules = ["Level23"] + ["Level23." + f.stem for f in sorted((root / "Level23").glob("*.lean"))]
if len(modules) != 75 or not (root / "Level23.lean").is_file():
    raise SystemExit("Eseguire da level23 nella v1.9.0 già compilata con lake build.")

with tempfile.TemporaryDirectory() as tmp:
    wd = Path(tmp)
    (wd / script.name).write_bytes(script.read_bytes())
    env = os.environ.copy()
    prefix = subprocess.check_output(["lake", "env", "lean", "--print-prefix"], text=True).strip()
    env["PATH"] = str(Path(prefix) / "bin") + os.pathsep + env["PATH"]
    lp = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    env["LEAN_PATH"] = os.pathsep.join(str((root / d).resolve()) for d in lp.split(os.pathsep) if d)
    env["LEAN_NUM_THREADS"] = "2"
    for cmd in [["lean", "-c", "CheckProject.c", "CheckProject.lean"],
                ["leanc", "-O2", "-o", "checkProjectBin", "CheckProject.c"],
                ["./checkProjectBin", *modules]]:
        subprocess.run(cmd, check=True, env=env, cwd=wd)
