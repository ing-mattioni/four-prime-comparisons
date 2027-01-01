"""Compile the candidate on a prebuilt trusted checkout, if present."""
from pathlib import Path
import argparse
import os
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
sys.path.insert(0, str(BASE))
from sources import imports, MARKERS


def output(cmd, cwd):
    return subprocess.check_output(cmd, cwd=cwd, text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path)
    root = parser.parse_args().checkout.resolve()
    lines = output([sys.executable, '-B', str(BASE/'sources.py'), str(root)], root)
    pinned = (BASE/'sources.txt').read_text().splitlines()[:len(MARKERS)+1]
    if lines.splitlines() != pinned:
        raise SystemExit('Selected source files differ from pinned gln snapshot.')
    candidate = HERE/'Weight.lean.in'
    modules = [m for m in imports(candidate.read_bytes()) if m != 'Extraction']
    lib = root/'.lake/build/lib/lean'
    missing = [m for m in modules if not (lib / (m.replace('.', '/') + '.olean')).is_file()]
    if missing:
        raise SystemExit('Missing native gln imports: ' + ', '.join(missing))
    prefix = Path(output(['lake', 'env', 'lean', '--print-prefix'], root))
    lean = prefix/'bin/lean'
    if 'version 4.34.1,' not in output([lean, '--version'], root):
        raise SystemExit('Expected the gln release toolchain (Lean 4.34.1).')
    search = output(['lake', 'env', 'printenv', 'LEAN_PATH'], root)
    with tempfile.TemporaryDirectory() as folder:
        env = os.environ.copy()
        env['LEAN_PATH'] = os.pathsep.join([folder] + [
            str((root/p).resolve()) for p in search.split(os.pathsep) if p])
        env['LEAN_NUM_THREADS'] = '1'
        for name, src in [('Extraction',BASE/'Extraction.lean'),('Weight',candidate)]:
            shutil.copyfile(src, Path(folder)/(name + '.lean'))
            subprocess.run([lean,'-DwarningAsError=true','-o',name+'.olean',name+'.lean'],
                           check=True, env=env, cwd=folder)
    print('Adapter elaboration and axiom checks completed with supplied dependencies.')


if __name__ == '__main__':
    main()
