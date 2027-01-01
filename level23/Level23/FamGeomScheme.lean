module
public import Level23.FamGeomField

/-!
The projective line, its standard chart and coordinate are those of
HZeroSchemeProjective. No assumption on the index of the integral order
is needed for this construction over the rationals.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry MvPolynomial
open Level23.ArtinMotive Level23.ArtinMotive.Geometry

namespace Level23.Artin.CubicFamily.Geom
noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gr" => homogeneousSubmodule (Fin 2) ℚ
local notation "R" => MvPolynomial (Fin 2) ℚ
local notation "U" => (MvPolynomial.X (0:Fin 2) : R)
local notation "V₁" => (MvPolynomial.X (1:Fin 2) : R)
local notation "A" => HomogeneousLocalization.Away gr U
local notation "Loc" => Localization.Away U

variable (m : Parameter)

def evaluate : R →+* F m :=
  (MvPolynomial.aeval ![(1 : F m),AdjoinRoot.root (poly m)]).toRingHom

theorem evaluate_first : evaluate m U = 1 := by
  change MvPolynomial.aeval _ _ = _
  rw [MvPolynomial.aeval_X]
  rfl

theorem evaluate_second : evaluate m V₁ = AdjoinRoot.root (poly m) := by
  change MvPolynomial.aeval _ _ = _
  rw [MvPolynomial.aeval_X]
  rfl

theorem evaluate_unit : IsUnit (evaluate m U) := (evaluate_first m) ▸ isUnit_one

def homogeneous : Loc →+* F m := IsLocalization.Away.lift U (evaluate_unit m)

def onChart : A →+* F m := (homogeneous m).comp (algebraMap A Loc)

theorem value_coordinate : onChart m coordinate = AdjoinRoot.root (poly m) := by
  have ht : (algebraMap A Loc) coordinate * (algebraMap R Loc) U = (algebraMap R Loc) V₁ := by
    rw [HomogeneousLocalization.algebraMap_apply,coordinate,
      HomogeneousLocalization.Away.val_mk,Localization.mk_eq_mk']
    simp
  have he := congrArg (homogeneous m) ht
  rw [map_mul, homogeneous, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
    evaluate_first, evaluate_second,mul_one] at he
  exact he

theorem onChart_surjective : Function.Surjective (onChart m) := by
  let : Algebra ℚ A := ((algebraMap (gr 0) A).comp (algebraMap ℚ (gr 0))).toAlgebra
  intro x
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective (g := poly m) x
  refine ⟨Polynomial.aeval coordinate p, ?_⟩
  have h := (Polynomial.aeval_algHom_apply (onChart m).toRatAlgHom coordinate p).symm
  rw [RingHom.toRatAlgHom_apply, RingHom.toRatAlgHom_apply,value_coordinate] at h
  exact h.trans (AdjoinRoot.aeval_eq (f := poly m) p)

def intoLine : Spec (CommRingCat.of (F m)) ⟶ projectiveLine :=
  Spec.map (CommRingCat.ofHom (onChart m)) ≫ chart

theorem over_rat : intoLine m ≫ projection = structureMap (F m) := by
  unfold intoLine projection chart structureMap
  rw [Category.assoc,Proj.awayι_toSpecZero_assoc,← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _))

theorem closed : IsClosedImmersion (intoLine m) := by
  have h₁ := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (onChart m))
    (onChart_surjective m)
  have h₂ := chart_open
  have h₃ := projection_separated
  have h₄ : IsFinite (intoLine m ≫ projection) := (over_rat m).symm ▸ Geometry.finite (F m)
  refine (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨IsFinite.of_comp _ projection,?_⟩
  unfold intoLine
  infer_instance

/-- Finite étale and smooth projective of relative dimension zero,
with an explicit closed immersion and all three geometric points. -/
structure IsCubicScheme : Prop where
  finite : IsFinite (structureMap (F m))
  etale : Etale (structureMap (F m))
  smooth : SmoothOfRelativeDimension 0 (structureMap (F m))
  proper : IsProper (structureMap (F m))
  projective : IsClosedImmersion (intoLine m)
  triangle : intoLine m ≫ projection = structureMap (F m)
  card : Fintype.card (GeometricPoint (F m)) = 3

theorem scheme : IsCubicScheme m where
  finite := Geometry.finite _
  etale := etale _
  smooth := smooth_zero _
  proper := proper _
  projective := closed m
  triangle := over_rat m
  card := by rw [← Fintype.card_congr (pointsEquiv (F m)),AlgHom.card,finrank]

end
end Level23.Artin.CubicFamily.Geom
