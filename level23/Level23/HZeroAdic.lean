module
public import Level23.HZeroTheorem
public import Level23.HZeroConditional

/-! The simple-image condition in the conditional theorem is provable
here at every auxiliary prime, directly on the cubic projector. -/
@[expose] public section
open scoped Classical
namespace Level23.ArtinMotive.CubicProjector
open Artin LineB
noncomputable section

local notation "Ω" => Points CubicField.F
local notation "σ" => pointsAction CubicField.F
variable {k : Type*} [Field k] (P : CubicProjector k)

theorem rep_congr {g h : Absolute} (he : σ g = σ h) : P.rep g = P.rep h := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext y
  rw [P.rep_apply,P.rep_apply,hZero_apply,hZero_apply,map_inv,map_inv,he]

theorem rep_factor :
    ∃ r : Equiv.Perm Ω → Module.End k (LinearMap.range P.op), P.rep = r ∘ σ := by
  refine ⟨fun s => P.rep (Function.surjInv points_surjective s),funext fun g => ?_⟩
  exact P.rep_congr (Function.surjInv_eq points_surjective (σ g)).symm

theorem finite_rep : (Set.range P.rep).Finite := by
  obtain ⟨r,hr⟩ := P.rep_factor
  rw [hr]
  exact (Set.finite_range r).subset (Set.range_comp_subset_range _ _)

theorem continuous_rep [TopologicalSpace (Module.End k (LinearMap.range P.op))] :
    Continuous P.rep := by
  obtain ⟨r,hr⟩ := P.rep_factor
  rw [hr]
  let : TopologicalSpace (Equiv.Perm Ω) := ⊥
  let : DiscreteTopology (Equiv.Perm Ω) := ⟨rfl⟩
  exact (continuous_of_discreteTopology : Continuous r).comp (pointsAction_continuous _)

variable [CharZero k]

theorem simple_part (hs : P.rep.IsIrreducible) :
    SimplePart (hZero k σ) (LinearMap.range P.op) := by
  have hn : 0 < Module.finrank k (LinearMap.range P.op) := by
    rcases P.simple_iff.mp hs with h|h
    · rw [P.line_rank h]; decide
    · rw [P.plane_rank h]; decide
  have : Nontrivial (LinearMap.range P.op) := Module.finrank_pos_iff.mp hn
  exact simple_realized_image P.rep (LinearMap.range P.op).subtype
    (Submodule.subtype_injective _) (Submodule.range_subtype _) (fun _ _ => rfl)

theorem simple_over_extension (hs : P.rep.IsIrreducible)
    {K : Type*} [Field K] [CharZero K] (i : k →+* K) :
    SimplePart (hZero K σ) (LinearMap.range (P.extend i).op) :=
  (P.extend i).simple_part (P.extend_simple i hs)

abbrev AdicCoefficients (ℓ : ℕ) [Fact ℓ.Prime] := AlgebraicClosure ℚ_[ℓ]

/-- Every embedding into an algebraic closure of ℚℓ works, including
ℓ = 2, 3 and 23. The topology on the endomorphism space is arbitrary,
since the action factors through a discrete finite permutation group. -/
theorem all_auxiliary_primes (Q : CubicProjector (AlgebraicClosure ℚ))
    (hs : Q.rep.IsIrreducible) (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (AlgebraicClosure ℚ →+* AdicCoefficients ℓ) ∧
    ∀ i : AlgebraicClosure ℚ →+* AdicCoefficients ℓ,
      SimplePart (hZero (AdicCoefficients ℓ) σ) (LinearMap.range (Q.extend i).op) ∧
      (Q.extend i).rep.IsIrreducible ∧
      Module.finrank (AdicCoefficients ℓ) (LinearMap.range (Q.extend i).op) =
        Module.finrank (AlgebraicClosure ℚ) (LinearMap.range Q.op) ∧
      (Set.range (Q.extend i).rep).Finite ∧
      ∀ _ : TopologicalSpace (Module.End (AdicCoefficients ℓ) (LinearMap.range (Q.extend i).op)),
        Continuous (Q.extend i).rep :=
  ⟨⟨(IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] AdicCoefficients ℓ).toRingHom⟩,
    fun i => ⟨Q.simple_over_extension hs i,Q.extend_simple i hs,Q.extend_rank i hs,
      (Q.extend i).finite_rep,fun _ => (Q.extend i).continuous_rep⟩⟩

end
end Level23.ArtinMotive.CubicProjector
