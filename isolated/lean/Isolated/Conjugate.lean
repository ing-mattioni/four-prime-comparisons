import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Large complex conjugates of algebraic integers

The minimal polynomial of a nonzero algebraic integer has a nonzero integral
constant term. Some root therefore has absolute value at least one.
We realize that root by an automorphism of the algebraic numbers, then
extend it to the complex numbers by fixing a transcendence basis.
-/

noncomputable section
namespace Isolated
open Polynomial

private theorem extend_aut {K : Type*} [Field K] [Algebra K ℂ] (s : K ≃+* K) :
    ∃ σ : ℂ ≃+* ℂ, ∀ a : K, σ (algebraMap K ℂ a) = algebraMap K ℂ (s a) := by
  obtain ⟨ι,v,hv⟩ := exists_isTranscendenceBasis' K ℂ
  let A := Algebra.adjoin K (Set.range v)
  letI : IsAlgClosure A ℂ := ⟨inferInstance, hv.isAlgebraic⟩
  let e : MvPolynomial ι K ≃ₐ[K] A := hv.1.aevalEquiv
  let φ : A ≃+* A := (e.symm.toRingEquiv.trans (MvPolynomial.mapEquiv ι s)).trans e.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ φ, fun a => ?_⟩
  change IsAlgClosure.equivOfEquiv ℂ ℂ φ (algebraMap A ℂ (algebraMap K A a)) =
    algebraMap A ℂ (algebraMap K A (s a))
  rw [IsAlgClosure.equivOfEquiv_algebraMap]
  change algebraMap A ℂ (e (MvPolynomial.map s.toRingHom (e.symm (algebraMap K A a)))) = _
  rw [e.symm.commutes]
  change algebraMap A ℂ (e (MvPolynomial.map s.toRingHom (MvPolynomial.C a))) = _
  rw [MvPolynomial.map_C]
  exact congrArg (algebraMap A ℂ) (e.commutes (s a))

private theorem realize {x y : ℂ} (hx : IsIntegral ℚ x) (h : IsConjRoot ℚ x y) :
    ∃ σ : ℂ ≃+* ℂ, σ x = y := by
  let K := algebraicClosure ℚ ℂ
  let a : K := ⟨x, mem_algebraicClosure_iff'.mpr hx⟩
  let b : K := ⟨y, mem_algebraicClosure_iff'.mpr (h.isIntegral hx)⟩
  have hc : IsConjRoot ℚ b a := (isConjRoot_algHom_iff K.val).mp h.symm
  obtain ⟨s,hs⟩ := hc.exists_algEquiv
  obtain ⟨σ,hσ⟩ := extend_aut (K := K) s.toRingEquiv
  refine ⟨σ, (hσ a).trans ?_⟩
  exact congrArg (algebraMap K ℂ) hs

private theorem large_factor (s : Multiset ℂ) (hs : s ≠ 0) (h : 1 ≤ ‖s.prod‖) :
    ∃ t ∈ s, 1 ≤ ‖t‖ := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul] at h
    rcases le_or_gt 1 ‖a‖ with ha | ha
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    have H : 1 < ‖s.prod‖ := by
      by_contra! hle
      exact ha.not_ge (h.trans (mul_le_of_le_one_right (norm_nonneg _) hle))
    have hn : s ≠ 0 := by intro e; rw [e] at H; simp at H
    obtain ⟨t,ht,ht'⟩ := ih hn H.le
    exact ⟨t,Multiset.mem_cons_of_mem ht,ht'⟩


/-- A nonzero algebraic integer has a complex conjugate of modulus at least one. -/
theorem exists_large_image {x : ℂ} (h : IsIntegral ℤ x) (h0 : x ≠ 0) :
    ∃ σ : ℂ →+* ℂ, 1 ≤ ‖σ x‖ := by
  have hx : IsIntegral ℚ x := h.tower_top
  let f := (minpoly ℚ x).map (algebraMap ℚ ℂ)
  have he : f = (minpoly ℤ x).map (algebraMap ℤ ℂ) := by
    unfold f
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq]
  have hi : (minpoly ℤ x).coeff 0 ≠ 0 := by
    intro hz
    have hc := minpoly.coeff_zero_ne_zero hx h0
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h, coeff_map, hz, map_zero] at hc
    exact hc rfl
  have hl : 1 ≤ ‖f.coeff 0‖ := by
    rw [he, coeff_map, eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hi
  have hm : f.Monic := (minpoly.monic hx).map _
  rw [coeff_zero_eq_prod_roots_of_monic_of_splits hm (IsAlgClosed.splits_domain _),
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hl
  have hroot : x ∈ f.roots :=
    (isConjRoot_iff_mem_minpoly_aroots hx).mp IsConjRoot.refl
  have hn : f.roots ≠ 0 := by intro heq; rw [heq] at hroot; simp at hroot
  obtain ⟨y,hy,hy'⟩ := large_factor _ hn hl
  obtain ⟨σ,hσ⟩ := realize hx ((isConjRoot_iff_mem_minpoly_aroots hx).mpr hy)
  exact ⟨σ.toRingHom, by simpa using hσ.symm ▸ hy'⟩

theorem exists_large_conjugate {x : ℂ} (h : IsIntegral ℤ x) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ σ : ℂ →+* ℂ, 1 ≤ ‖σ x * (σ x - 1)‖ := by
  obtain ⟨σ,hσ⟩ := exists_large_image (h.mul (h.sub isIntegral_one))
    (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  exact ⟨σ, by simpa using hσ⟩

end Isolated
