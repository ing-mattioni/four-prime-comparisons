import Isolated.FiniteBase

namespace Isolated.FiniteCert

/-- Two consecutive parity-normalized symmetric powers. -/
def seqW (e : ℕ) (u : W) : ℕ → W × W
  | 0 => ((1,0),u.sub (e+1,0))
  | k+1 =>
    let w := seqW e u k
    (w.2, ((u.sub (2,0)).mul w.2).sub w.1)

def qW (m : ℕ) (u : W) := (seqW (m%2) u (m/2)).1

/-- Twelve times the comparison polynomial. -/
def iW (m : ℕ) (u : W) : W :=
  let v := u.sub (1,0)
  let w := W.sub (4,0) u
  let c := w.mul (W.mul (4,0) (qW m (1,0)))
  if m%2=0 then
    ((u.mul c).add ((u.mul v).mul (m+1,0))).sub
      ((v.mul w).mul (W.mul (3,0) (qW m (0,0))))
  else c.add (v.mul (2*(m+1),0))

def fW (m : ℕ) (u : W) := (W.mul (12,0) (qW m u)).sub (iW m u)

def gW (m : ℕ) (u : W) : W :=
  let g := (u.sub (2,0)).sq
  let y := W.mul (if m%2=0 then ((1,0) : W) else u) (iW m u).sq
  let z := W.mul (if m%2=0 then ((1,0) : W) else g) (iW m g).sq
  (((W.sub (4,0) u).mul y.sq).sub (W.mul (576,0) y)).add (W.mul (144,0) (u.mul z))

/-- The nonconstant Bézout coefficients are supplied as signed lists. -/
def horner (B : ℕ) : List W → W
  | [] => (0,0)
  | a::l =>
    let v := horner B l
    (v.1*B+a.1, v.2*B+a.2)

structure Cert where
  d : ℕ
  n : ℕ
  a : List W
  b : List W

def diff (m : ℕ) (w : Cert) (B : ℕ) : W :=
  let t : W := (B,0)
  let y := t.mul (t.sub (4,0))
  let z := y.mul (t.sub (1,0))
  (((horner B w.a).mul (fW m t)).add ((horner B w.b).mul (gW m t))).sub
    (W.mul (w.n,0) z.sq)

/-- The check uses natural addition and multiplication, with a final comparison. -/
def test (m : ℕ) (w : Cert) : Bool :=
  let B := 2^w.d
  let u := diff m w B
  let v := diff m w 1
  decide (0 < w.n) && decide (v.1 < B) && decide (v.2 < B) && (u.1 == u.2)

end Isolated.FiniteCert
