module
public import Level23.Standard
public import Level23.IntegralRoots

@[expose] public section

/-!
# Pullback to the absolute Galois group of ℚ

Choose an embedding of the splitting field in an algebraic closure.
Its image is a finite intermediate extension. Its pointwise stabilizer
is therefore open in the Krull topology and lies in the restriction kernel.
-/

namespace Level23.Artin
noncomputable section

abbrev Absolute := Gal(AlgebraicClosure ℚ/ℚ)

def embedding : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift

local instance : Algebra K (AlgebraicClosure ℚ) := embedding.toAlgebra

/-- Restrict an absolute Galois automorphism to the cubic's splitting field. -/
def restriction : Absolute →* G := AlgEquiv.restrictNormalHom K

theorem restriction_surjective : Function.Surjective restriction :=
  AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := K) (AlgebraicClosure ℚ)

theorem restriction_continuous : Continuous restriction := by
  apply continuous_of_continuousAt_one restriction
  apply continuousAt_def.mpr
  intro N hN
  rw [map_one] at hN
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨embedding.fieldRange, Module.Finite.equiv embedding.equivFieldRange.toLinearEquiv, ?_⟩
  intro σ hσ
  have he : restriction σ = 1 := by
    apply AlgEquiv.ext
    intro x
    apply (algebraMap K (AlgebraicClosure ℚ)).injective
    refine (AlgEquiv.restrictNormal_commutes σ K x).trans ?_
    exact hσ ⟨embedding x, x, rfl⟩
  change restriction σ ∈ N
  rw [he]
  exact mem_of_mem_nhds hN

/-- The irreducible two-dimensional Artin representation over ℂ. -/
def absoluteRho : Representation ℂ Absolute (Fin 2 → ℂ) :=
  complexStd (perm.comp restriction)

theorem absoluteRho_apply (σ : Absolute) :
    absoluteRho σ = complexStd perm (restriction σ) := rfl

theorem absoluteRho_irreducible : absoluteRho.IsIrreducible :=
  complexStd_irreducible _ (perm_bij.2.comp restriction_surjective)

theorem absoluteRho_finite : (Set.range absoluteRho).Finite := by
  apply (Set.finite_range (complexStd perm)).subset
  rintro _ ⟨σ, rfl⟩
  exact ⟨restriction σ, rfl⟩

/-- Continuity holds for any topology on the space of endomorphisms,
since restriction is continuous and its target is discrete. -/
theorem absoluteRho_continuous [TopologicalSpace (Module.End ℂ (Fin 2 → ℂ))] :
    Continuous absoluteRho :=
  (continuous_of_discreteTopology : Continuous (complexStd perm)).comp restriction_continuous

theorem absoluteRho_continuous_apply (v : Fin 2 → ℂ) :
    Continuous (fun σ ↦ absoluteRho σ v) :=
  (continuous_of_discreteTopology : Continuous (fun g ↦ complexStd perm g v)).comp
    restriction_continuous

end
end Level23.Artin
