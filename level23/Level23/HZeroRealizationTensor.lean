module

public import Level23.HZeroRealization
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The previous span condition expressed as the surjectivity of the linear
comparison map from the tensor product of the source endomorphisms. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits Representation
open scoped TensorProduct
namespace Level23.LineB
noncomputable section

variable {k K G V : Type*} [Field k] [Field K] [Algebra k K] [Monoid G] [AddCommGroup V]
  [Module K V] (ρ : Representation K G V)
  {C : Type*} [Category* C] [Preadditive C] [Linear k C] {X : C}
  (Φ : K ⊗[k] (X ⟶ X) →ₗ[K] IntertwiningMap ρ ρ)

def comparisonOnEnd : (X ⟶ X) →ₛₗ[algebraMap k K] IntertwiningMap ρ ρ where
  toFun f := Φ (1 ⊗ₜ[k] f)
  map_add' f g := by rw [TensorProduct.tmul_add,map_add]
  map_smul' a f := by
    rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one,
      TensorProduct.tmul_eq_smul_one_tmul,map_smul]

theorem comparison_range :
    LinearMap.range Φ = Submodule.span K (Set.range (comparisonOnEnd ρ Φ)) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    induction x using TensorProduct.inductionOn
    · rename_i a f
      rw [TensorProduct.tmul_eq_smul_one_tmul,map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f,rfl⟩)
    · rw [map_add]
      exact add_mem ‹_› ‹_›
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact ⟨1 ⊗ₜ[k] f,rfl⟩

variable [IsAlgClosed k] [HasKernels C] [Simple X] [FiniteDimensional k (X ⟶ X)]
  [Nontrivial V] [ρ.IsSemisimpleRepresentation]

theorem irreducible_of_comparison_surjective
    (hΦ : Φ (1 ⊗ₜ[k] 𝟙 X) = 1) (hs : Function.Surjective Φ) : ρ.IsIrreducible := by
  refine irreducible_of_realization_span ρ (comparisonOnEnd ρ Φ) hΦ ?_
  unfold SpansCommutant
  rwa [← comparison_range,LinearMap.range_eq_top]

theorem irreducible_iff_comparison_surjective [IsAlgClosed K] [FiniteDimensional K V]
    (hΦ : Φ (1 ⊗ₜ[k] 𝟙 X) = 1) : ρ.IsIrreducible ↔ Function.Surjective Φ := by
  rw [irreducible_iff_realization_span ρ (comparisonOnEnd ρ Φ) hΦ, SpansCommutant,
    ← comparison_range,LinearMap.range_eq_top]

end
end Level23.LineB
