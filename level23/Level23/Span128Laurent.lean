module
public import Level23.Span128Density
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.MvPolynomial.Eval

/-! The affine coordinates of a finite group times the multiplicative group.
Each component has Kronecker coordinates. Both the torus coordinate and its
inverse are recorded. We prove an exact density criterion component by component. -/
@[expose] public section
open scoped Classical
namespace Level23.LineB.Density
noncomputable section

variable {Γ k H : Type*} [Field k]

def coordinates (a : Γ × kˣ) : Option (Option Γ) → k
  | none => a.2.val
  | some none => a.2.val⁻¹
  | some (some b) => if b = a.1 then 1 else 0

/-- On each component every coordinate polynomial is Laurent in t.
A sufficiently high power of t clears all negative exponents. -/
theorem clear (g : Γ) (p : MvPolynomial (Option (Option Γ)) k) :
    ∃ (n : ℕ) (f : Polynomial k), ∀ t : kˣ,
      f.eval t.val = t.val ^ n * MvPolynomial.eval (coordinates (g,t)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0,Polynomial.C a,fun _ => by simp⟩
  | add p r hp hr =>
    obtain ⟨n,f,hf⟩ := hp
    obtain ⟨m,e,he⟩ := hr
    refine ⟨n+m,Polynomial.X^m * f + Polynomial.X^n * e,fun t => ?_⟩
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_pow,Polynomial.eval_X,hf,he,map_add,
      pow_add,mul_add,← mul_assoc,← mul_assoc,mul_comm (t.val^m) (t.val^n)]
  | mul_X p a hp =>
    obtain ⟨n,f,hf⟩ := hp
    rcases a with _|(_|b)
    · refine ⟨n,f * Polynomial.X,fun t => ?_⟩
      rw [Polynomial.eval_mul,Polynomial.eval_X,hf,map_mul,MvPolynomial.eval_X,mul_assoc]
      rfl
    · refine ⟨n+1,f,fun t => ?_⟩
      rw [hf,map_mul,MvPolynomial.eval_X,pow_succ,mul_assoc]
      change _ = _ * (t.val * (_ * t.val⁻¹))
      rw [mul_left_comm t.val,mul_inv_cancel₀ t.ne_zero,mul_one]
    · refine ⟨n,f * Polynomial.C (if b = g then 1 else 0),fun t => ?_⟩
      rw [Polynomial.eval_mul,Polynomial.eval_C,hf,map_mul,MvPolynomial.eval_X,mul_assoc]
      rfl

variable [Group Γ] [Group H]

def fibre (q : H →* Γ × kˣ) (g : Γ) : Set k :=
  {u | ∃ h, (q h).1 = g ∧ (q h).2.val = u}

theorem dense_iff (q : H →* Γ × kˣ) [Infinite k] :
    Dense q coordinates ↔ ∀ g, (fibre q g).Infinite := by
  constructor
  · intro hd g hf
    let r : MvPolynomial (Option (Option Γ)) k :=
      MvPolynomial.X (some (some g)) *
        ∏ b ∈ hf.toFinset, (MvPolynomial.X none - MvPolynomial.C b)
    have hval (a : Γ × kˣ) :
        MvPolynomial.eval (coordinates a) r =
        (if g = a.1 then 1 else 0) * ∏ b ∈ hf.toFinset, (a.2.val - b) := by
      simp only [r,map_mul,map_prod,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,coordinates]
    have hzero (h : H) : MvPolynomial.eval (coordinates (q h)) r = 0 := by
      rw [hval]
      split
      · next he =>
        have hb : (q h).2.val ∈ hf.toFinset :=
          hf.mem_toFinset.mpr ⟨h,he.symm,rfl⟩
        rw [Finset.prod_eq_zero hb (sub_self _),mul_zero]
      · rw [zero_mul]
    obtain ⟨u,hu⟩ := (hf.insert 0).exists_notMem
    have hu' : u ≠ 0 := fun h => hu (Or.inl h)
    have t := hd r hzero (g,Units.mk0 u hu')
    rw [hval,ite_eq_left rfl,one_mul] at t
    obtain ⟨b,hb,he⟩ := Finset.prod_eq_zero_iff.mp t
    apply hu
    right
    rw [show u = b from sub_eq_zero.mp he]
    exact hf.mem_toFinset.mp hb
  · intro h p hp
    rintro ⟨g,t⟩
    obtain ⟨n,f,hf⟩ := clear g p
    have hz : f = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (h g).mono
      rintro _ ⟨a,rfl,rfl⟩
      change f.eval _ = _
      rw [hf,hp,mul_zero]
    have he := hf t
    rw [hz,Polynomial.eval_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ t.ne_zero)

end
end Level23.LineB.Density
