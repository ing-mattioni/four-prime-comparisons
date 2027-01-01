"""Compare the audit and optional combined kernel replay to the frozen reports.

Run from the archive root after compiling the local library. Python 3.10+.
"""
import argparse
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent / 'level23'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--audit-only', action='store_true', help='omit the combined kernel replay')
    args = parser.parse_args()
    env = os.environ.copy()
    for key in ['LEAN_PATH', 'LEAN_SRC_PATH']:
        env.pop(key, None)
    env['LEAN_NUM_THREADS'] = '1'
    version = subprocess.check_output(['lake', 'env', 'lean', '--version'],
                                      env=env, cwd=PROJECT, text=True)
    if 'version 4.35.0,' not in version:
        raise SystemExit('Lean 4.35.0 is required')
    expect = (HERE / 'core.txt').read_text().splitlines()
    imports = [line[7:] for line in (HERE / 'CoreAudit.lean').read_text().splitlines()
               if line.startswith('import ') and line != 'import Lean']
    files = sorted('Level23.'+p.stem for p in (PROJECT / 'Level23').glob('*.lean'))
    if len(set(expect)) != 690 or imports != expect or sorted(expect) != files+['lineaB118.Extraction']:
        raise SystemExit('The 690 source files and the two checkers must agree')
    for module in expect:
        obj = PROJECT / '.lake/build/lib/lean' / (module.replace('.', '/')+'.olean')
        if not obj.is_file():
            raise SystemExit(f'Missing {obj}. Run the local build first.')
    def compare(command, expected, ordered):
        raw = subprocess.check_output(['lake','env','lean','-DwarningAsError=true',*command],
                                      cwd=PROJECT, env=env, text=True)
        reference=(HERE / expected).read_text()
        if (raw != reference if ordered else sorted(raw.splitlines()) != sorted(reference.splitlines())):
            raise SystemExit(f'Different result from {expected}')
        print(raw if ordered else raw.splitlines()[-1], flush=True)
    compare(['../verification/CoreAudit.lean'],'core-audit.txt',False)
    if not args.audit_only:
        compare(['--run','../verification/KernelCheck.lean'],'kernel.txt',True)


if __name__ == '__main__':
    main()
