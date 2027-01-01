module
public import Level23.Span128Weights
public import Level23.Span128Subquotients
public import Level23.CellGraded

/-! Identification with the graded model from the v1.25 library. -/

@[expose] public section
open scoped Classical
namespace Level23.LineB.Density
noncomputable section
open Artin Tate Representation

variable {Γ k V W : Type} [Group Γ] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k Γ V) (σ : Representation k Γ W) (r s : ℕ)

def total : Representation k (Γ × kˣ) (Fin (r+1) → V) :=
  family (U := fun _ : Fin (r+1) => V) fun j => weight ρ j.val

theorem regular_total [Finite Γ] : Regular coordinates (total ρ r) :=
  regular_family (U := fun _ : Fin (r+1) => V) (fun j => weight ρ j.val)
    (fun j => regular_weight ρ j.val)

variable (q : Absolute →* Γ) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k)

theorem total_comp :
    (total ρ r).comp (joint q ℓ i) = Cell.graded (ρ.comp q) ℓ r i := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  funext j
  change weight ρ j.val (joint q ℓ i g) (v j) = power ℓ j.val i g • ρ (q g) (v j)
  rw [weight_apply,zpow_natCast,power_eq]
  rfl

variable [CharZero k] [Finite Γ]

def gradedLattice (hq : Function.Surjective q) :
    Subrepresentation (Cell.graded (ρ.comp q) ℓ r i) ≃o Subrepresentation (total ρ r) := by
  rw [← total_comp]
  exact lattice (cyclo_dense q ℓ i hq) (regular_total ρ r)

def gradedHom (hq : Function.Surjective q) :
    IntertwiningMap (total ρ r) (total σ s) ≃ₗ[k]
      IntertwiningMap (Cell.graded (ρ.comp q) ℓ r i) (Cell.graded (σ.comp q) ℓ s i) := by
  rw [← total_comp,← total_comp]
  exact restrictHom (cyclo_dense q ℓ i hq) (regular_total ρ r) (regular_total σ s)

theorem graded_subquotient (hq : Function.Surjective q)
    (M : Subrepresentation (Cell.graded (ρ.comp q) ℓ r i))
    (N : Subrepresentation M.toRepresentation) :
    ∃ τ : Representation k (Γ × kˣ) (M.toSubmodule ⧸ N.toSubmodule),
      Regular coordinates τ ∧ τ.comp (joint q ℓ i) = N.quotient ∧
        (N.quotient.IsIrreducible ↔ τ.IsIrreducible) := by
  revert N M
  rw [← total_comp]
  exact subquotient (cyclo_dense q ℓ i hq) (regular_total ρ r)

end
end Level23.LineB.Density
