module
public import Level23.FamGeomField

/-! Any number field gives a closed subscheme of the rational projective
line via a power basis. Specializing to the normal closure yields a smooth,
proper, finite étale scheme with six geometric points. -/
@[expose] public section
open CategoryTheory AlgebraicGeometry MvPolynomial
open Level23.ArtinMotive Level23.ArtinMotive.Geometry
namespace Level23.ArtinMotive.Geometry.PowerChart
noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gr" => homogeneousSubmodule (Fin 2) ℚ
local notation "R" => MvPolynomial (Fin 2) ℚ
local notation "U" => (MvPolynomial.X (0:Fin 2) : R)
local notation "V₁" => (MvPolynomial.X (1:Fin 2) : R)
local notation "A" => HomogeneousLocalization.Away gr U
local notation "Loc" => Localization.Away U

variable (K : Type) [Field K] [NumberField K]

def generator : K := (Field.powerBasisOfFiniteOfSeparable ℚ K).gen

def evaluate : R →+* K :=
  (MvPolynomial.aeval ![(1 : K),generator K]).toRingHom

theorem evaluate_first : evaluate K U = 1 := by
  change MvPolynomial.aeval _ _ = _
  rw [MvPolynomial.aeval_X]
  rfl

theorem evaluate_second : evaluate K V₁ = generator K := by
  change MvPolynomial.aeval _ _ = _
  rw [MvPolynomial.aeval_X]
  rfl

theorem evaluate_unit : IsUnit (evaluate K U) := (evaluate_first K) ▸ isUnit_one

def homogeneous : Loc →+* K := IsLocalization.Away.lift U (evaluate_unit K)

def onChart : A →+* K := (homogeneous K).comp (algebraMap A Loc)

theorem value_coordinate : onChart K coordinate = generator K := by
  have ht : (algebraMap A Loc) coordinate * (algebraMap R Loc) U = (algebraMap R Loc) V₁ := by
    rw [HomogeneousLocalization.algebraMap_apply,coordinate,
      HomogeneousLocalization.Away.val_mk,Localization.mk_eq_mk']
    simp
  have he := congrArg (homogeneous K) ht
  rw [map_mul, homogeneous, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
    evaluate_first, evaluate_second,mul_one] at he
  exact he

theorem onChart_surjective : Function.Surjective (onChart K) := by
  let : Algebra ℚ A := ((algebraMap (gr 0) A).comp (algebraMap ℚ (gr 0))).toAlgebra
  intro x
  obtain ⟨p,rfl⟩ := (Field.powerBasisOfFiniteOfSeparable ℚ K).exists_eq_aeval' x
  refine ⟨Polynomial.aeval coordinate p, ?_⟩
  have h := (Polynomial.aeval_algHom_apply (onChart K).toRatAlgHom coordinate p).symm
  rw [RingHom.toRatAlgHom_apply, RingHom.toRatAlgHom_apply,value_coordinate] at h
  exact h

def intoLine : Spec (CommRingCat.of K) ⟶ projectiveLine :=
  Spec.map (CommRingCat.ofHom (onChart K)) ≫ chart

theorem over_rat : intoLine K ≫ projection = structureMap K := by
  unfold intoLine projection chart structureMap
  rw [Category.assoc,Proj.awayι_toSpecZero_assoc,← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _))

theorem closed : IsClosedImmersion (intoLine K) := by
  have h₁ := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (onChart K))
    (onChart_surjective K)
  have h₂ := chart_open
  have h₃ := projection_separated
  have h₄ : IsFinite (intoLine K ≫ projection) := (over_rat K).symm ▸ Geometry.finite K
  refine (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨IsFinite.of_comp _ projection,?_⟩
  unfold intoLine
  infer_instance


end
end Level23.ArtinMotive.Geometry.PowerChart

namespace Level23.Artin.CubicFamily.Split
noncomputable section

variable (m : Parameter)

abbrev intoLine := PowerChart.intoLine (L m)

structure IsSplittingScheme : Prop where
  finite : IsFinite (structureMap (L m))
  etale : Etale (structureMap (L m))
  smooth : SmoothOfRelativeDimension 0 (structureMap (L m))
  proper : IsProper (structureMap (L m))
  projective : IsClosedImmersion (intoLine m)
  triangle : intoLine m ≫ projection = structureMap (L m)
  card : Fintype.card (GeometricPoint (L m)) = 6

theorem scheme : IsSplittingScheme m where
  finite := Geometry.finite _
  etale := etale _
  smooth := smooth_zero _
  proper := proper _
  projective := PowerChart.closed (L m)
  triangle := PowerChart.over_rat (L m)
  card := by rw [← Fintype.card_congr (pointsEquiv (L m)),AlgHom.card,degree]

end
end Level23.Artin.CubicFamily.Split
