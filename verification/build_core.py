"""Fresh compilation of the local library and its aggregators. Run from level23/."""
from pathlib import Path
import concurrent.futures as cf, re, os, subprocess, sys
from time import monotonic
start=monotonic()
out=Path('.lake/build/lib/lean').resolve()
search=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip().split(os.pathsep)
os.environ['LEAN_PATH']=os.pathsep.join(str(Path(p).resolve()) for p in search if p)
os.environ['LEAN_NUM_THREADS']='1'
os.environ['PATH']=subprocess.check_output(['lake','env','lean','--print-prefix'],text=True).strip()+'/bin:'+os.environ['PATH']
assert 'version 4.35.0,' in subprocess.check_output(['lean','--version'],text=True)
sources={str(p.with_suffix('')).replace('/','.'):p for p in [*Path('Level23').glob('*.lean'),Path('lineaB118/Extraction.lean'),*Path('.').glob('Level23*.lean')]}
assert len(sources)==702
pending={m:set(re.findall(r'^(?:public )?import (\S+)',f.read_text(),re.M)) & sources.keys() for m,f in sources.items()}
if any((out/f.with_suffix('.olean')).exists() for f in sources.values()):raise SystemExit('Use a clean project build directory')
def build(m):
    p=sources[m]; dest=out/p.with_suffix('.olean')
    dest.parent.mkdir(parents=True,exist_ok=True)
    subprocess.run(['lean','-o',dest,p],check=True)
    print('Compiled',m,flush=True)
done=set()
jobs=int(sys.argv[1]) if len(sys.argv)>1 else 3
with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
    running={}
    while pending or running:
        for m in sorted(pending):
            if len(running)>=jobs: break
            if pending[m]<=done:
                running[pool.submit(build,m)]=m
                del pending[m]
        assert running
        for f in cf.wait(running,return_when=cf.FIRST_COMPLETED).done:
            f.result()
            done.add(running.pop(f))
print('Local compilation passed for',len(done),'modules.')
