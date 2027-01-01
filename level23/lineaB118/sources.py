"""Audit a gln source archive, without executing any third-party code.

The direct imports of gln/Weight.lean.in select a source dependency graph.
The recorded graph is a static estimate, not the proof-term dependency DAG.
"""
from pathlib import Path
import argparse
import hashlib
import re
import tarfile

HERE = Path(__file__).resolve().parent
REV = '2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474'
CHALLENGE = '7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d'
MARKERS = {
    'Challenge.lean': [
        'def Completes {K : Type}',
        'def IsIrreducible {G E : Type}',
        'structure IsExact (wt : AutomorphicTensorProduct.CF F → ℤ)',
        'cuspidal : A.card = 1 ↔ IsIrreducible R',
        'def Motive.Hom (M N : Motive k E)',
        'def IsPart (w : ℤ)',
        'structure IsReciprocity [NumberField k]',
        'theorem automorphyOfMotives :',
    ],
    'lean-toolchain': ['leanprover/lean4:v4.34.1'],
    'lakefile.toml': ['d13f23b723b8a846827a245b89c10fc7d3f11612'],
    'Results/Main.lean': ['theorem hasse_weil_smooth_proper', 'theorem automorphyOfMotives'],
    'Results/Clauses/Motives/HomologicalMotives/ChowMain.lean': ['theorem motiveResult'],
    'Results/Clauses/Motives/Chow/HomologicalMotives.lean': ['theorem automorphy_of'],
    'Results/Clauses/Motives/Projectors/Statement.lean': [
        'cuspidal : A.card = 1 ↔ IsIrreducible R', 'factors : IsSerreFactors σ R D w'],
    'Results/Clauses/Motives/Projectors/PureFrobeniusSystem.lean': [
        'theorem exists_lFunction', '(card_eq_one_iff I.reciprocity c g alg sat)'],
    'Results/AllFields/TensorMotives/Defs.lean': ['def IsPart (w : ℤ)'],
    'Results/AllFields/TensorMotives/Statement.lean': ['structure IsReciprocity', 'def TensorResult'],
    'Results/AllFields/TensorMotives/Main.lean': ['theorem tensorResult'],
    'Results/AllFields/TensorMotives/AutomorphicWeightPart.lean': [
        'theorem serves_nat', 'theorem serves :', 'theorem choices'],
    'Results/Clauses/LFunctions/SerreFactors/UnitaryTwist.lean': [
        'theorem unit (h : IsExact', 'theorem linv_twist_eq_shift'],
    'Results/Clauses/LFunctions/SerreFactors/Main.lean': [
        'theorem serreFactorsOfExact', 'Collection.Top.langlandsGroup.2.2.rootNumber'],
    'Results/Clauses/NumberFields/HasseWeilTransport/Assembly.lean': ['theorem poles_eq'],
    'Reciprocity/LocalLanglands/Compatibility/Statement.lean': [
        'def RootNumber :', 'def inverseArchimedeanLFactor'],
    'Reciprocity/LocalLanglands/Compatibility/Interface.lean': ['def Completes {K : Type}'],
}
IMPORT = re.compile(rb'^(?:(?:meta|public|private) +)*import +(?:all +)?([^ \t\r\n]+)',re.M)


def imports(data):
    return [entry.decode() for entry in IMPORT.findall(data)]


def read_archive(path):
    selected, graph, stats = {}, {}, {}
    with tarfile.open(path, 'r|gz', bufsize=2**20) as tar:
        for member in tar:
            if not member.isfile():
                continue
            prefix, _, name = member.name.partition('/')
            if prefix != 'gln-' + REV:
                raise ValueError(f'Unexpected revision prefix {prefix}')
            if name not in MARKERS and not name.endswith('.lean'):
                continue
            raw = tar.extractfile(member).read()
            if name in MARKERS:
                if name in selected:
                    raise ValueError(f'Duplicate {name}')
                selected[name] = raw
            if name.endswith('.lean'):
                mod = name[:-5].replace('/', '.')
                if mod in graph:
                    raise ValueError(f'Duplicate module {mod}')
                graph[mod] = imports(raw)
                stats[mod] = (len(raw), raw.count(b'\n'), hashlib.sha256(raw).digest())
    return selected, graph, stats


def source_check(selected):
    if hashlib.sha256(selected['Challenge.lean']).hexdigest() != CHALLENGE:
        raise ValueError('Challenge digest mismatch')
    for path, phrases in sorted(MARKERS.items()):
        raw = selected[path]
        lines = raw.decode().splitlines()
        hits = []
        for phrase in phrases:
            found = [i for i, line in enumerate(lines, 1) if phrase in line]
            if not found:
                raise ValueError(f'Missing {phrase!r} in {path}')
            hits.append(','.join(map(str, found)))
        print(hashlib.sha256(raw).hexdigest(), path, *hits)


def dependencies(roots, graph, stats):
    deps, outside = set(), set()
    todo = list(roots)
    while todo:
        node = todo.pop()
        if node in deps:
            continue
        if node not in graph:
            outside.add(node)
            continue
        deps.add(node)
        todo.extend(graph[node])
    if not set(roots) <= deps or 'Challenge' in deps:
        raise ValueError('Missing proof module or dependence on Challenge')
    digest = hashlib.sha256()
    for module in sorted(deps):
        digest.update(module.encode() + b'\0' + stats[module][2])
    print('Roots', *roots)
    print('Modules', len(deps), 'bytes', sum(stats[m][0] for m in deps),
          'newlines', sum(stats[m][1] for m in deps))
    print('Source tree digest', digest.hexdigest())
    print('External packages', *sorted({m.partition('.')[0] for m in outside}))
    print('Challenge imported', 'Challenge' in deps)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, help='Pinned tar.gz or checked-out tree')
    args = parser.parse_args()
    print('Revision', REV)
    if args.source.is_dir():
        source_check({n: (args.source / n).read_bytes() for n in MARKERS})
        return
    selected, graph, stats = read_archive(args.source)
    source_check(selected)
    adapter = (HERE / 'gln/Weight.lean.in').read_bytes()
    roots = [r for r in imports(adapter) if r != 'Extraction']
    dependencies(roots, graph, stats)
    dependencies(['Results.All'], graph, stats)


if __name__ == '__main__':
    main()
