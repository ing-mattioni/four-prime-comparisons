"""Generate and typecheck the native proof against projected, conditional signatures.
No gln implementation, global existence proof, or import is assumed here.
"""
from pathlib import Path
import tempfile
import subprocess

HERE = Path(__file__).resolve().parent
HEAD = (HERE / 'Signature.lean.in').read_text()
ADAPTER = (HERE / 'Weight.lean.in').read_text()


def block(start, end):
    return ADAPTER[ADAPTER.index(start):ADAPTER.index(end)]


def contract():
    body = block('def Match', 'private theorem properties') + block(
        'theorem weight', 'end Level23.LineB.GLN')
    # Drop unused fields of abstract gln records and refer to named premises.
    replacements = [
        ('LocalLanglandsTheory.Completes', 'Completed'),
        ('A,n,U,D,t,lf,parts', 'A,n,D,t,lf,parts'),
        ('Chow.Tensor.Auto.serves M w τ (properties F E)', 'Premises.serves M w τ'),
        ('L,hL,_,_,hp', 'L,hL,hp'),
        ('Factor.unit gs.compatible', 'gs.compatible.tempered'),
        ('Collection.Top.langlandsGroup.2.2.rootNumber F _ unit', 'Premises.arch F _ unit'),
        ('MainClauses.ArithmeticGeometry.Field.poles_eq', 'Premises.pole'),
        ('Factor.linv_twist_eq_shift (A := A) (w := w)\n    LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal', 'Premises.shift A w'),
        ('AutomorphicTensorProduct.Pl F', 'Pl F'),
        ('lf.automorphic.1', 'lf.automorphic'),
        ('rn.2.1 (fun μ h => (rn.2.2 μ _ _ _ _ h).1)', 'rn.1 (fun μ h => rn.2 μ _ _ _ _ h)'),
        ('fixed_choices M i v τ', 'Premises.choices M i v τ'),
    ]
    for src, dst in replacements:
        if body.count(src) != 1:
            raise ValueError(f'Projection requires review for {src}')
        body = body.replace(src, dst)
    audit = ADAPTER[ADAPTER.index('#print axioms'):].replace('Level23.LineB.GLN.', 'Level23.LineB.Signature.')
    return HEAD + '\n' + body + 'end Level23.LineB.Signature\nend\n' + audit


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / 'ProjectedSignature.lean'
        source.write_text(contract())
        subprocess.run(['lean', '-DwarningAsError=true', source], check=True)
    print('Projected signatures only. Premises supplied as arguments. No gln imports.')
