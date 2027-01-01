module
public import Level23.UnitaryUniqueness
public import Level23.GlobalCoefficient
public import Level23.UnitaryCanonical
public import Level23.PeterssonL2

/-! Reconstruction up to unique unitary equivalence from the explicit
matrix coefficients, with no reference to the eta product in the input data. -/
@[expose] public section
open NumberField
namespace Level23.Adelic.Automorphic
open Orbit Tensor
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem finite_reconstruction (v : Place)
    (ρ : G (localRing v) →* (E ≃ₗᵢ[ℂ] E)) (x : E)
    (hcyc : ∀ W : Submodule ℂ E, IsClosed (W : Set E) → (∀ g, ρ g x ∈ W) → W = ⊤)
    (h : ∀ g, inner ℂ x (ρ g x) = finiteAnswer v g) :
    ∃! U : E ≃ₗᵢ[ℂ] Yp v,
      U x = primeVector v 1 ∧ ∀ g y, U (ρ g y) = primeAction v g (U y) := by
  refine Gram.cyclic_equivalence ρ (primeAction v) x (primeVector v 1) hcyc ?_
    (fun g => (h g).trans (prime_coefficient v g).symm)
  intro W hc hw
  apply prime_total v W hc
  intro g
  simpa only [primeAction_vector,mul_one] using hw g

theorem real_reconstruction (ρ : G ℝ →* (E ≃ₗᵢ[ℂ] E)) (x : E)
    (hcyc : ∀ W : Submodule ℂ E, IsClosed (W : Set E) → (∀ g, ρ g x ∈ W) → W = ⊤)
    (h : ∀ g, inner ℂ x (ρ g x) = infinityCoeff g) :
    ∃! U : E ≃ₗᵢ[ℂ] Yreal,
      U x = realVector 1 ∧ ∀ g y, U (ρ g y) = realAction g (U y) := by
  refine Gram.cyclic_equivalence ρ realAction x (realVector 1) hcyc ?_ ?_
  · intro W hc hw
    apply real_total W hc
    intro g
    simpa only [realAction_vector,mul_one] using hw g
  intro g
  rw [h,realAction_vector,mul_one,real_inner,inv_one,one_mul,
    petersson.real_coefficient weak_holomorphic]

theorem global_reconstruction (ρ : G A →* (E ≃ₗᵢ[ℂ] E)) (x : E)
    (hcyc : ∀ W : Submodule ℂ E, IsClosed (W : Set E) → (∀ g, ρ g x ∈ W) → W = ⊤)
    (h : ∀ g, inner ℂ x (ρ g x) = globalAnswer g) :
    ∃! U : E ≃ₗᵢ[ℂ] petersson.H,
      U x = orbit 1 ∧ ∀ g y, U (ρ g y) = petersson.π g (U y) := by
  refine Gram.cyclic_equivalence ρ petersson.π x (orbit 1) hcyc ?_
    (fun g => (h g).trans (cyclic_coefficient g).symm)
  intro W hc hw
  apply petersson.cyclic W hc
  intro g
  have hh := W.smul_mem scalar⁻¹ (hw g)
  rwa [global_orbit,orbit,smul_smul,inv_mul_cancel₀ scalar_ne_zero,one_smul] at hh

end
end Level23.Adelic.Automorphic
