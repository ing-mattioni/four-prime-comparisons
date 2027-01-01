module
public import Level23.HZeroScheme

/-!
# An explicit projective embedding for the cubic

On the standard chart X₀ ≠ 0 of Proj ℚ[X₀,X₁] send X₁/X₀ to the chosen
generator of the cubic field. The map on the chart is a closed immersion.
Its composite with the open immersion of the chart is still a monomorphism,
and is finite by separatedness of the projective line and finiteness of
the source over ℚ. Thus the composite itself is a closed immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MvPolynomial
open Level23.CubicField OMA.S_mo_317088

namespace Level23.ArtinMotive.Geometry
noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gr" => homogeneousSubmodule (Fin 2) ℚ
local notation "R" => MvPolynomial (Fin 2) ℚ
local notation "U" => (MvPolynomial.X (0:Fin 2) : R)
local notation "V" => (MvPolynomial.X (1:Fin 2) : R)
local notation "A" => HomogeneousLocalization.Away gr U
local notation "L" => Localization.Away U

/-- The projective line with its usual homogeneous coordinate ring. -/
abbrev projectiveLine : Scheme := Proj gr

/-- The map from the ground field to the degree-zero part is an isomorphism. -/
theorem degreeZero_bijective : Function.Bijective (algebraMap ℚ (gr 0)) := by
  constructor
  · intro a b hab
    have e : (C a : R) = C b := congrArg Subtype.val hab
    simpa using congrArg constantCoeff e
  intro p
  have hp : p.val.totalDegree = 0 := (totalDegree_zero_iff_isHomogeneous _).mpr p.property
  exact ⟨_,Subtype.ext (totalDegree_eq_zero_iff_eq_C.mp hp).symm⟩

def projection : projectiveLine ⟶ Spec (CommRingCat.of ℚ) :=
  Proj.toSpecZero gr ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (gr 0)))

theorem projection_separated : IsSeparated projection := by
  unfold projection
  infer_instance

theorem coordinate_degree : U ∈ gr 1 := isHomogeneous_X _ _

def chart : Spec (CommRingCat.of A) ⟶ projectiveLine :=
  Proj.awayι gr U coordinate_degree (by decide)

theorem chart_open : IsOpenImmersion chart := by
  unfold chart
  infer_instance

def evaluation : R →+* F :=
  (MvPolynomial.aeval ![(1 : F),AdjoinRoot.root cubic]).toRingHom

theorem evaluation_first : evaluation U = 1 := by
  change MvPolynomial.aeval _ _ = _
  rw [MvPolynomial.aeval_X]
  rfl

theorem evaluation_second : evaluation V = AdjoinRoot.root cubic := by
  change MvPolynomial.aeval _ _ = _
  rw [MvPolynomial.aeval_X]
  rfl

theorem evaluation_unit : IsUnit (evaluation U) := evaluation_first ▸ isUnit_one

def homogeneousEval : L →+* F := IsLocalization.Away.lift U evaluation_unit

def chartMap : A →+* F := homogeneousEval.comp (algebraMap A L)

def coordinate : A :=
  HomogeneousLocalization.Away.mk gr coordinate_degree 1 V (by
    rw [one_smul]
    exact isHomogeneous_X _ _)

theorem chartMap_coordinate : chartMap coordinate = AdjoinRoot.root cubic := by
  have ht : (algebraMap A L) coordinate * (algebraMap R L) U = (algebraMap R L) V := by
    rw [HomogeneousLocalization.algebraMap_apply,coordinate,
      HomogeneousLocalization.Away.val_mk,Localization.mk_eq_mk']
    simp
  have he := congrArg homogeneousEval ht
  rw [map_mul, homogeneousEval, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
    evaluation_first, evaluation_second,mul_one] at he
  exact he

theorem chartMap_surjective : Function.Surjective chartMap := by
  let : Algebra ℚ A := ((algebraMap (gr 0) A).comp (algebraMap ℚ (gr 0))).toAlgebra
  intro x
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective (g := cubic) x
  refine ⟨Polynomial.aeval coordinate p, ?_⟩
  have h := (Polynomial.aeval_algHom_apply chartMap.toRatAlgHom coordinate p).symm
  rw [RingHom.toRatAlgHom_apply, RingHom.toRatAlgHom_apply,chartMap_coordinate] at h
  exact h.trans (AdjoinRoot.aeval_eq (f := cubic) p)

def cubicEmbedding : Spec (CommRingCat.of F) ⟶ projectiveLine :=
  Spec.map (CommRingCat.ofHom chartMap) ≫ chart

theorem cubicEmbedding_over : cubicEmbedding ≫ projection = structureMap F := by
  unfold cubicEmbedding projection chart structureMap
  rw [Category.assoc,Proj.awayι_toSpecZero_assoc,← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _))

theorem cubicEmbedding_closed : IsClosedImmersion cubicEmbedding := by
  have h₁ := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom chartMap) chartMap_surjective
  have h₂ := chart_open
  have h₃ := projection_separated
  have h₄ : IsFinite (cubicEmbedding ≫ projection) := cubicEmbedding_over.symm ▸ finite F
  refine (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨IsFinite.of_comp _ projection,?_⟩
  unfold cubicEmbedding
  infer_instance

/-- Projectivity via a closed immersion into projective one-space over ℚ. -/
theorem projective :
    ∃ i : Spec (CommRingCat.of F) ⟶ projectiveLine,
      IsClosedImmersion i ∧ i ≫ projection = structureMap F :=
  ⟨cubicEmbedding,cubicEmbedding_closed,cubicEmbedding_over⟩

end
end Level23.ArtinMotive.Geometry
