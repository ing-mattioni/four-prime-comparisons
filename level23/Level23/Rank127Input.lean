module
public import Level23.Rank127Local

/-! Interface for the external, weight-zero strong Artin input.
Only ONE lift at ONE prime of the finite extension per rational prime
is required, including at the bad primes. Frobenius is arithmetic,
so the partner uses the dual when starting in the geometric convention.
The catalogue and its interpretation as actual automorphic forms are
external. This file does not establish strong Artin. -/
@[expose] public section
open NumberField Module Polynomial Level23.Artin Level23.Reciprocity Level23.Cell
open scoped Classical ComplexConjugate
namespace Level23.LineB.Rank127
noncomputable section

open Corner Tate
local notation "Qbar" => AlgebraicClosure ℚ

structure Catalogue where
  Object : Type*
  unitaryCusp : Object → Prop
  rank : Object → ℕ
  level : Object → ℝ
  data : Object → Factors
  valid : ∀ π, unitaryCusp π → (data π).Valid

variable (A : Catalogue)

section Input

variable {F V : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (R : Representation ℂ Gal(F/ℚ) V)

def FiniteAt (p : Nat.Primes) (D : ℂ[X]) : Prop :=
  ∃ (Q : Ideal (𝓞 F)) (_ : Q.IsMaximal) (_ : Q.LiesOver (Ideal.span {(p.val : ℤ)}))
    (g : Gal(F/ℚ)) (_ : IsArithFrobAt ℤ g Q)
    (h : ∀ x ∈ Local.inv R (Q.inertia _), R g x ∈ Local.inv R (Q.inertia _)),
    Local.factor R (Q.inertia _) g h = D

structure WeightZero (π : A.Object) : Prop where
  cusp : A.unitaryCusp π
  dim : A.rank π = finrank ℂ V
  finite : ∀ p : Nat.Primes, FiniteAt R p ((A.data π).poly p)
  level : ∀ e : Nat.Primes → ℚ, (Function.support e).Finite →
    (∀ (p : Nat.Primes) (Q : Ideal (𝓞 F)) [Q.IsMaximal]
      [Q.LiesOver (Ideal.span {(p.val : ℤ)})], artinExponent R Q = e p) →
    A.level π = conductor e
  infinity : ∀ a b : ℕ, a + b = finrank ℂ V →
    (∀ u : F →ₐ[ℚ] ℂ, ∃ d : Gal(F/ℚ), (∀ x, u (d x) = conj (u x)) ∧
      (R d).charpoly = (X-1)^a * (X+1)^b) →
    (A.data π).scale = scale (A.level π) a b

/-- Only representations over ℂ of a *finite* Galois group. No ℓ-adic
representation, Tate power, absolute inertia or shifted L-function occurs. -/
def StrongArtin : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (S : Representation ℂ Gal(L/ℚ) W), S.IsIrreducible → ∃ π, WeightZero A S π

end Input

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
  {Y k : Type} [Field k] [NumberField k]
  [Fintype Y] [DecidableEq Y] {σ : Gal(F/ℚ) →* Equiv.Perm Y}
  (P : Piece σ k) (u : k →+* ℂ) {a b : ℕ} {π : A.Object}

theorem finite_data (hz : WeightZero A (P.extend u).rep π) (p : Nat.Primes) :
    (A.data π).poly p = (P.localEuler p).map u := by
  obtain ⟨Q,hQ,hq,g,hg,hs,hh⟩ := hz.finite p
  obtain ⟨_,he⟩ := P.all_lifts u p Q g hg
  exact hh.symm.trans he

theorem level_data (hz : WeightZero A (P.extend u).rep π) :
    A.level π = conductor (valuation F P) := by
  apply hz.level _ (valuation_finite F P)
  intro p Q _ _
  exact (P.exponent_complex Q u).trans (valuation_at F P p Q)

omit [IsGalois ℚ F] [NumberField k] in
theorem gamma_data (hz : WeightZero A (P.extend u).rep π)
    (hp : Parities F P a b) :
    (A.data π).scale = scale (A.level π) a b := by
  refine hz.infinity a b (hp.rank.trans (P.rank_extend u).symm) ?_
  intro v
  obtain ⟨c,hc,he⟩ := hp.arch v
  exact ⟨c,hc,he ℂ u⟩

theorem all_data (hz : WeightZero A (P.extend u).rep π)
    (hp : Parities F P a b) (j : ℕ) :
    factors F P u a b j = tate (A.data π) j := by
  rw [factors_eq]
  have he := funext (finite_data A F P u hz)
  have hc := gamma_data A F P u hz hp
  rw [level_data A F P u hz] at hc
  exact congrArg (fun D => tate D j) ((congrArg₂ Factors.mk he hc).symm)

end
end Level23.LineB.Rank127
