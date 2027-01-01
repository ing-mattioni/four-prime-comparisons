module

public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple

/-!
# When a simple object has an irreducible realization

This reduction is independent of the level-23 example. Suppose a realization
sends an object X over k to a representation over K via a field embedding.
The image of End(X) need only generate a subspace containing all equivariant
projectors. Semisimplicity is used to extend a proposed invariant subspace
to a splitting. Neither semisimplicity nor the assertion on projectors is
inferred from simplicity of X.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Representation
open scoped MonoidAlgebra
namespace Level23.LineB
noncomputable section

/-- A semisimple module is simple if it is nonzero and its endomorphism
ring has no proper idempotent. No finiteness hypothesis is used. -/
theorem simple_of_no_proper_idempotent {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Nontrivial M] [IsSemisimpleModule R M]
    (h : ∀ p : Module.End R M, IsIdempotentElem p → p = 0 ∨ p = 1) :
    IsSimpleModule R M := by
  refine (isSimpleModule_iff R M).mpr ⟨fun U => ?_⟩
  obtain ⟨W,hw⟩ := exists_isCompl U
  have he := Submodule.range_projection hw
  rcases h _ (Submodule.isIdempotentElem_projection hw) with h0|h1
  · left
    rw [← he,h0,LinearMap.range_zero]
  · right
    rw [← he,h1]
    exact LinearMap.range_id

variable {K G V : Type*} [Field K] [Monoid G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)

/-- Equivariant idempotents that are scalar can only select zero or the whole space. -/
theorem scalar_projector (p : IntertwiningMap ρ ρ) (hp : IsIdempotentElem p)
    (hs : ∃ c : K, c • (1 : IntertwiningMap ρ ρ) = p) : p = 0 ∨ p = 1 := by
  obtain ⟨c,rfl⟩ := hs
  by_cases hc : c = 0
  · left
    rw [hc, zero_smul]
  right
  apply smul_right_injective (IntertwiningMap ρ ρ) hc
  change c • (c • (1 : IntertwiningMap ρ ρ)) = c • 1
  exact hp.eq

theorem irreducible_of_scalar_projectors [Nontrivial V] [ρ.IsSemisimpleRepresentation]
    (h : ∀ p : IntertwiningMap ρ ρ, IsIdempotentElem p →
      ∃ c : K, c • (1 : IntertwiningMap ρ ρ) = p) :
    ρ.IsIrreducible := by
  have : Nontrivial ρ.asModule := inferInstanceAs (Nontrivial V)
  have : IsSemisimpleModule K[G] ρ.asModule :=
    ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp inferInstance
  apply ρ.irreducible_iff_isSimpleModule_asModule.mpr
  apply simple_of_no_proper_idempotent
  intro p hp
  let e := IntertwiningMap.equivAlgEnd (ρ := ρ)
  have he := hp.map e.symm
  rcases scalar_projector ρ _ he (h _ he) with h0|h1
  · left
    exact e.symm.injective (h0.trans (map_zero e.symm).symm)
  · right
    exact e.symm.injective (h1.trans (map_one e.symm).symm)

section
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {ι : k →+* K} {X : C}
    (T : (X ⟶ X) →ₛₗ[ι] IntertwiningMap ρ ρ)

/-- This condition on the endomorphism comparison is surjectivity after
allowing K-linear combinations of realized endomorphisms. -/
def SpansCommutant : Prop := Submodule.span K (Set.range T) = ⊤

/-- The restricted comparison condition only concerns projectors. -/
def CoversProjectors : Prop := ∀ p : IntertwiningMap ρ ρ, IsIdempotentElem p →
  p ∈ Submodule.span K (Set.range T)

variable [IsAlgClosed k] [HasKernels C] [Simple X] [FiniteDimensional k (X ⟶ X)]

theorem realized_span_scalar (hT : T (𝟙 X) = 1) :
    Submodule.span K (Set.range T) = K ∙ (1 : IntertwiningMap ρ ρ) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨f,rfl⟩
    obtain ⟨a,rfl⟩ := endomorphism_simple_eq_smul_id k f
    rw [map_smulₛₗ,hT]
    exact Submodule.mem_span_singleton.mpr ⟨ι a,rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨_,hT⟩

theorem irreducible_of_realization_idempotents [Nontrivial V] [ρ.IsSemisimpleRepresentation]
    (hT : T (𝟙 X) = 1) (hp : CoversProjectors ρ T) : ρ.IsIrreducible := by
  apply irreducible_of_scalar_projectors ρ
  intro p h
  have hm := hp p h
  rw [realized_span_scalar ρ T hT] at hm
  exact Submodule.mem_span_singleton.mp hm

theorem irreducible_of_realization_span [Nontrivial V] [ρ.IsSemisimpleRepresentation]
    (hT : T (𝟙 X) = 1) (hs : SpansCommutant ρ T) : ρ.IsIrreducible := by
  apply irreducible_of_realization_idempotents ρ T hT
  intro p _
  rw [show Submodule.span K (Set.range T) = ⊤ from hs]
  exact Submodule.mem_top

/-- Over an algebraically closed target field in finite dimension, the comparison
for a simple object is also necessary. It is substantive arithmetic input. -/
theorem irreducible_iff_realization_span [Nontrivial V] [ρ.IsSemisimpleRepresentation]
    [IsAlgClosed K] [FiniteDimensional K V] (hT : T (𝟙 X) = 1) :
    ρ.IsIrreducible ↔ SpansCommutant ρ T := by
  refine ⟨fun h => ?_,irreducible_of_realization_span ρ T hT⟩
  unfold SpansCommutant
  apply top_unique
  intro p _
  obtain ⟨c,hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ) |>.surjective p
  rw [← hc,IntertwiningMap.algebraMap_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hT⟩)

end
end
end Level23.LineB
