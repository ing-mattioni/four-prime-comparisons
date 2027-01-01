"""Static inventory for OpenAI Math 389. Streams a tar.gz, never extracts code.
Usage: curl -fsSL URL | python3 -B bridge130/sources.py
This is deliberately not a replacement for Lean's import elaboration or Comparator.
"""
import hashlib, json, re, sys, tarfile
from pathlib import Path
from collections import Counter
REV = 'a2bbc6fd79ca59f967fa6599169d1e688ca75185'
ROOT = 'math-' + REV + '/lean/'
TESTS = 'HeckeRiemannHypothesis UnramifiedFontaineMazur GeneralizedRamanujan GrandRiemannHypothesis StrongArtin LanglandsFunctoriality GlobalLanglandsGroup WeightMonodromy GaloisReciprocity HasseWeil BlochKato'.split()
KEEP = ['lean-toolchain','lake-manifest.json','docs/389.md','formalization.yaml']
EXTRA = ['GlobalLanglandsGroup/Fun/Functoriality','GlobalLanglandsGroup/Analytic',
         'GaloisReciprocity/Reciprocity','GaloisReciprocity/Hasse/HasseWeil',
         'GaloisReciprocity/Hasse/ZetaFunctions','GlobalLanglandsGroup/Closure/CompletedFunctions',
         'GlobalLanglandsGroup/Zeros','GaloisReciprocity/Hasse/System/Target',
         'GaloisReciprocity/Selection','CoreReciprocity']
PREFIX = 'OAI/NumberTheory/Langlands/'
for t in TESTS:
    KEEP += ['ComparatorChallenges/'+t+e for e in ('.lean','.json')]
    KEEP += [PREFIX+'Challenges/'+t+'.lean']
KEEP += [PREFIX+x+'.lean' for x in EXTRA]
def sha(a):
    return hashlib.sha256(a).hexdigest()
def module(p):
    return p[:-5].replace('/','.')
def closure(mod):
    found, stack = set(),[mod]
    while stack:
        v=stack.pop()
        if v in found: continue
        found.add(v)
        stack.extend(i for i in deps.get(v,()) if i in deps)
    return found
def tree(mods):
    return sha(''.join(f'{digests[x]}  {x}\n' for x in sorted(mods)).encode())
def signature(s,name):
    text=s[s.rindex('theorem '+name):]
    return ' '.join(text[:text.index(':= by')].split())
deps, digests, size, lines, tokens, keep = {}, {}, {}, {}, {}, {}
imports=re.compile(rb'^[ \t]*(?:(?:public|meta|private|import_all)\s+)*import(?:[ \t]+all)?[ \t]+([^\s;]+)',re.M)
flags=re.compile(rb'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|sorryAx)\b')
comments=re.compile(rb'/-.*?-/|--[^\n]*|"(?:[^"\\]|\\.)*"',re.S)
with tarfile.open(fileobj=sys.stdin.buffer,mode='r|gz',bufsize=1024**2) as ar:
    for m in ar:
        if not m.isfile() or not m.name.startswith(ROOT): continue
        p=m.name[len(ROOT):]
        if not (p.endswith('.lean') or p in KEEP): continue
        data=ar.extractfile(m).read()
        if p in KEEP: keep[p]=data
        if not p.endswith('.lean'): continue
        n=module(p)
        if n in deps: raise ValueError(n)
        digests[n]=sha(data)
        size[n]=len(data)
        lines[n]=data.count(b'\n')+int(not data.endswith(b'\n'))
        a=comments.sub(b' ',data) if (flags.search(data) or b'/-' in data[:350]) else data
        deps[n]=[i.decode() for i in imports.findall(a)]
        if f:=flags.findall(a): tokens[n]=Counter(i.decode() for i in f)
        if len(deps)%10000==0: print('Examined',len(deps),'Lean sources',file=sys.stderr,flush=True)
if not all(p in keep for p in KEEP): raise ValueError([p for p in KEEP if p not in keep])
def report(label,mods):
    counts=Counter()
    for x in mods: counts.update(tokens.get(x,{}))
    unknown={i for m in mods for i in deps[m] if i.startswith(('OAI.','ComparatorChallenges.')) and i not in deps}
    print(label, len(mods), sum(lines[x] for x in mods), sum(size[x] for x in mods), tree(mods),
          'missing project imports',len(unknown),'flags',dict(sorted(counts.items())))
    if unknown: print('missing', sorted(unknown)[:16])
print('Revision',REV)
print('Lean',keep['lean-toolchain'].decode().strip())
print('Mathlib',next(p['rev'] for p in json.loads(keep['lake-manifest.json'])['packages'] if p['name']=='mathlib'))
print('Name | modules | lines | bytes | SHA-256 over sorted source digests and module names | missing local imports | possible markers')
allmods=set()
for t in TESTS:
    j=json.loads(keep['ComparatorChallenges/'+t+'.json'])
    assert sorted(j['permitted_axioms'])==['Classical.choice','Quot.sound','propext'] and j['enable_nanoda']
    assert len(j['theorem_names'])==1
    name=j['theorem_names'][0].split('.')[-1]
    p,q=[j[k].replace('.','/')+'.lean' for k in ['challenge_module','solution_module']]
    assert signature(keep[p].decode(),name)==signature(keep[q].decode(),name)
    assert not flags.search(keep[q])
    s=closure(module(q))
    assert not any(m.startswith('ComparatorChallenges.') for m in s)
    report(t,s)
    allmods|=s
report('11-combined',allmods)
extended=set(allmods)
for p in EXTRA:
    s=closure(module(PREFIX+p+'.lean'))
    extended|=s
    if not s<=allmods: report(p,s)
report('with-internal-results',extended)
for m in sorted(set(tokens)&extended)[:75]:
    print('scan',m,sorted(tokens[m].items()))
print('Scanned file count',len(deps))
print('11 signatures and configurations OK. Static scan only. No kernel verdict.')
for p in sorted(KEEP): print(sha(keep[p]),p)
