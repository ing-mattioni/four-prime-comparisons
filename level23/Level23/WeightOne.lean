module
public import Level23.RealStructure
public import Level23.Satake
public import Level23.ConductorMatrix
public import Level23.ArtinMotive
public import Level23.CubicIndUnramified

/-! The normalized classical form, the Artin motive, its induced representation,
and their common completion. We use both real gamma factors, conductor 23
and sign +1. The Euler product is valid on Re(s)>1. -/
@[expose] public section
open scoped ComplexConjugate
open Complex Representation
namespace Level23.Classical
noncomputable section

def Complete (Λ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Λ ∧ (∀ s : ℂ, Λ s = conj (Λ (1 - conj s))) ∧
  ∀ s : ℂ, 1 < s.re →
    HasProd (fun p : Nat.Primes =>
      ((roots p.val).map (fun a => 1 - a * (p.val : ℂ) ^ (-s))).prod⁻¹)
        (Λ s / ((23 : ℂ) ^ (s / 2) * (Gammaℝ s * Gammaℝ (s + 1))))

theorem complete : Complete Artin.completed := by
  refine ⟨Artin.completed_entire, functional, fun s hs => ?_⟩
  obtain ⟨D,_⟩ := Artin.models_exist
  rw [quotient hs]
  simpa only [fun p : Nat.Primes => product p.val p.property, Artin.LocalModel.denominator_eq]
    using Artin.euler_product D hs

open Artin Artin.CubicInduction ArtinMotive CubicField

/-- Identification of the induced representation directly with the
complex realization of the reduced rational Artin summand. -/
def induced_motive :
    (ind Habs.subtype (Monomial.line chiAbs)).Equiv (reduced ℂ (pointsAction F)) :=
  absoluteInduced.trans cubic_equivalence.symm

theorem level23 :
    Normal (fun n => (e n : ℂ)) 0 (-I) ∧ Complete Artin.completed ∧
    (∀ N, IsArtinConductor rho N ↔ N = 23) ∧
    Module.finrank ℚ (augmentation ℚ (Points F)) = 2 ∧
    orderOf chiAbs = 3 ∧
    Nonempty ((ind Habs.subtype (Monomial.line chiAbs)).Equiv (reduced ℂ (pointsAction F))) ∧
    (∀ p : ℕ, p.Prime → (∀ x ∈ roots p, x ^ 6 = 1) ∧ IsIntegral ℤ (e p : ℂ)) :=
  ⟨normal, complete, conductor_iff, cubic_dimension ℚ, order_chiAbs, ⟨induced_motive⟩, algebraic⟩

end
end Level23.Classical
