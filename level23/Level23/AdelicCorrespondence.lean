module
public import Level23.AdelicPolynomial
public import Level23.AdelicCuspidal
public import Level23.WeightOne

/-! The completed L-function directly from the adelic double coset operator. -/
@[expose] public section
open NumberField MeasureTheory UpperHalfPlane OMA.P_mo_398280_R1_H4
open scoped ComplexConjugate
namespace Level23.Adelic
noncomputable section

def productAt (x : G A) (s : ℂ) (p : Nat.Primes) : ℂ :=
  ((denominator p x).eval ((p.val : ℂ) ^ (-s)))⁻¹

theorem adelic_product (x : G A) {s : ℂ} (hs : 1 < s.re) :
    HasProd (productAt x s) (etaL s) := by
  rw [etaL_eq_series hs]
  have hx : productAt x s = fun p : Nat.Primes =>
      (primeDenom p ((p.val : ℂ) ^ (-s)))⁻¹ := by
    funext p
    rw [productAt,denominator_eq,primeDenom]
  rw [hx]
  exact eta_euler_product hs

theorem completed_product (x : G A) {s : ℂ} (hs : 1 < s.re) :
    HasProd (productAt x s)
      (Artin.completed s / ((23 : ℂ) ^ (s / 2) * (Complex.Gammaℝ s * Complex.Gammaℝ (s+1)))) := by
  rw [Classical.quotient hs]
  exact adelic_product x hs

open Artin Artin.CubicInduction in
theorem level23 :
    Continuous lift ∧ (∃ C : ℝ, ∀ x, ‖lift x‖ ≤ C) ∧ (∀ x, lift x ≠ 0) ∧
    (∀ q x, lift (diagonal q * x) = lift x) ∧
    (∀ x k, arch k = 1 → finitePart k ∈ K1 → lift (x * k) = lift x) ∧
    (∀ z : ℍ, lift (join (z.toSL2R : Adelic.G ℝ) 1) = Real.sqrt z.im * fFun z) ∧
    (∀ u x, lift (x * scalar2 u) = omega (QuotientGroup.mk u) * lift x) ∧
    orderOf omega = 2 ∧
    (∀ x, (∫ a, along x a ∂μ) = 0) ∧
    (∀ p x, denominator p x = (etaEuler p.val).map (Int.castRingHom ℂ)) ∧
    (∀ x s, 1 < Complex.re s → HasProd (productAt x s) (etaL s)) ∧
    (∀ ξ : Idelic.C D →ₜ* ℂ, Idelic.Unramified D ξ → ξ ≠ 1 → IsHeckeProduct ξ etaL) ∧
    (∀ N, IsArtinConductor rho N ↔ N = 23) ∧
    Differentiable ℂ completed ∧ (∀ s, completed s = conj (completed (1 - conj s))) :=
  ⟨lift_continuous,bounded,everywhere_nonzero,left,right,Adelic.restriction,omega_action,
    omega_order,cuspidal,denominator_eq,fun x _ hs => adelic_product x hs,
    fun _ hu hn => (hecke_comparison hu hn).2.2.1,conductor_iff,
    completed_entire,Classical.functional⟩

end
end Level23.Adelic
