module

public import Level23.FamPoissonShift
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Fourier.ZMod

/-!
Grouping the integral lattice by residues. All formulas include c = 1.
The additive character uses the positive sign, as in Mathlib's stdAddChar.
-/
@[expose] public section
open Real
namespace Level23.FamPoisson
noncomputable section

def gauss (A B C a : ℤ) (c : ℕ) [NeZero c] (q : ℤ × ℤ) : ℂ :=
  ∑ x : ZMod c, ∑ y : ZMod c,
    ZMod.stdAddChar ((a : ZMod c) * ((A : ZMod c)*x^2+(B : ZMod c)*x*y+(C : ZMod c)*y^2) + x*(q.2:ZMod c)-y*(q.1:ZMod c))

def ratTerm (A B C a : ℤ) (c : ℕ) (t : ℝ) (p : ℤ × ℤ) :=
  Complex.exp (Complex.ofReal (-2*Real.pi*t*Q A B C p) +
    Complex.ofReal (2*Real.pi*a*Q A B C p/c)*Complex.I)

variable {A B C : ℤ} {N t : ℝ}

theorem norm_ratTerm (a : ℤ) (c : ℕ) (p : ℤ × ℤ) :
    ‖ratTerm A B C a c t p‖ = term A B C t p := by
  rw [ratTerm, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_exp, Complex.ofReal_re]
  rfl

theorem summable_ratTerm (ha : 0 < A) (hn : 0 < N) (hd : 4*(A:ℝ)*C-(B:ℝ)^2=N)
    (ht : 0 < t) (a : ℤ) (c : ℕ) :
    Summable (ratTerm A B C a c t) :=
  Summable.of_norm_bounded (summable (by exact_mod_cast ha) hn hd ht)
    (fun p => (norm_ratTerm _ _ p).le)

/-- The integer value at a lattice point expressed in the standard character. -/
theorem ratTerm_std (a : ℤ) (c : ℕ) [NeZero c] (p : ℤ × ℤ) :
    ratTerm A B C a c t p = Complex.ofReal (term A B C t p) *
      ZMod.stdAddChar ((a : ZMod c) * ((A : ZMod c)*(p.1 : ZMod c)^2 + (B : ZMod c)*(p.1 : ZMod c)*(p.2 : ZMod c) + (C : ZMod c)*(p.2 : ZMod c)^2)) := by
  let m := a * (A*p.1^2+B*p.1*p.2+C*p.2^2)
  have he : (m : ZMod c) = (a : ZMod c) * (A*(p.1 : ZMod c)^2 +
      B*p.1*p.2 + C*(p.2 : ZMod c)^2) := by simp [m]
  rw [ratTerm,term,Complex.exp_add,Complex.ofReal_exp,← he,ZMod.stdAddChar_coe]
  congr 2
  unfold m Q
  push_cast
  ring

def splitInt (c : ℕ) [NeZero c] : ZMod c × ℤ ≃ ℤ :=
  Equiv.ofBijective (fun p => (p.1.val : ℤ) + (c : ℤ) * p.2) (by
    constructor
    · rintro ⟨x,n⟩ ⟨y,m⟩ h
      change (x.val : ℤ) + c*n = (y.val : ℤ) + c*m at h
      have hx := (ZMod.intCast_eq_iff c ((x.val : ℤ) + c*n) x).mpr ⟨n,rfl⟩
      have hy := (ZMod.intCast_eq_iff c ((y.val : ℤ) + c*m) y).mpr ⟨m,rfl⟩
      rw [h,hy] at hx
      subst y
      exact Prod.ext rfl (mul_left_cancel₀ (by exact_mod_cast NeZero.ne c)
        (add_left_cancel h))
    · intro m
      obtain ⟨n,hn⟩ := (ZMod.intCast_eq_iff c m (m : ZMod c)).mp rfl
      exact ⟨((m : ZMod c),n),hn.symm⟩)

def splitLattice (c : ℕ) [NeZero c] : (ZMod c × ZMod c) × (ℤ × ℤ) ≃ ℤ × ℤ :=
  (Equiv.prodProdProdComm _ _ _ _).trans ((splitInt c).prodCongr (splitInt c))

theorem splitLattice_apply {c : ℕ} [NeZero c] (r : ZMod c × ZMod c) (p : ℤ × ℤ) :
    splitLattice c (r,p) =
      ((r.1.val : ℤ) + c*p.1,(r.2.val : ℤ) + c*p.2) := rfl

def residueChar (A B C a : ℤ) {c : ℕ} [NeZero c] (r : ZMod c × ZMod c) :=
  ZMod.stdAddChar ((a : ZMod c) * ((A : ZMod c)*r.1^2+(B : ZMod c)*r.1*r.2+(C : ZMod c)*r.2^2))

def fraction {c : ℕ} (x : ZMod c) : ℝ := x.val / (c : ℝ)

theorem split_ratTerm (a : ℤ) {c : ℕ} [NeZero c] (r : ZMod c × ZMod c) (p : ℤ × ℤ) :
    ratTerm A B C a c t (splitLattice c (r,p)) =
      Complex.ofReal (shiftTerm A B C (c^2*t) (fraction r.1) (fraction r.2) p) *
        residueChar A B C a r := by
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  rw [ratTerm_std,splitLattice_apply]
  congr 1
  · rw [term,shiftTerm,Q,Qs,fraction,fraction]
    congr 2
    push_cast
    field_simp
    ring
  · simp [residueChar]

theorem sum_residues (ha : 0 < A) (hn : 0 < N) (hd : 4*(A:ℝ)*C-(B:ℝ)^2=N)
    (ht : 0 < t) (a : ℤ) (c : ℕ) [NeZero c] :
    (∑' p, ratTerm A B C a c t p) =
      ∑ r : ZMod c × ZMod c, Complex.ofReal
        (∑' p, shiftTerm A B C (c^2*t) (fraction r.1) (fraction r.2) p) *
          residueChar A B C a r := by
  have hs := (splitLattice c).summable_iff.mpr (summable_ratTerm ha hn hd ht a c)
  change Summable (fun p => ratTerm A B C a c t (splitLattice c p)) at hs
  rw [← (splitLattice c).tsum_eq,hs.tsum_prod,tsum_fintype]
  apply Finset.sum_congr rfl
  intro r _
  rw [Complex.ofReal_tsum,← tsum_mul_right]
  exact tsum_congr fun p => split_ratTerm a r p

end
end Level23.FamPoisson
