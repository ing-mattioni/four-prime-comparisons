module
public import Level23.HZeroAlgebraImages

/-!
# Geometric points of a number field over ℚ

We identify morphisms over Spec ℚ from Spec ℚbar to Spec E with embeddings.
Precomposition by Spec(g) on the former corresponds to the absolute Galois
action by postcomposition on the latter. This is the finite étale model of
degree zero, and does not use a general theory of derived cohomology.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry

namespace Level23.ArtinMotive.Geometry
noncomputable section

open Artin CubicField
local notation "Qbar" => AlgebraicClosure ℚ

def structureMap (E : Type) [Field E] [CharZero E] :
    Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ E))

variable (E : Type) [Field E] [NumberField E]

theorem finite : IsFinite (structureMap E) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

theorem etale : Etale (structureMap E) := by
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
  exact RingHom.etale_algebraMap.mpr
    ⟨Algebra.FormallyEtale.of_isSeparable ℚ E,Algebra.FinitePresentation.of_finiteType.mp
      inferInstance⟩

theorem smooth_zero : SmoothOfRelativeDimension 0 (structureMap E) :=
  (Etale.iff_smoothOfRelativeDimension_zero _).mp (etale E)

theorem smooth : Smooth (structureMap E) := by
  have := etale E
  infer_instance

theorem proper : IsProper (structureMap E) := by
  have := finite E
  infer_instance

/-- All morphisms over the specified ground field. -/
def GeometricPoint := {x : Spec (CommRingCat.of Qbar) ⟶ Spec (CommRingCat.of E) //
    x ≫ structureMap E = structureMap Qbar}

theorem over_rat (φ : E →+* Qbar) :
    Spec.map (CommRingCat.ofHom φ) ≫ structureMap E = structureMap Qbar := by
  rw [structureMap,structureMap,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _))

/-- The bijection uses full faithfulness of Spec on commutative rings. -/
def pointsEquiv : Points E ≃ GeometricPoint E where
  toFun x := ⟨Spec.map (CommRingCat.ofHom x.toRingHom),over_rat E x.toRingHom⟩
  invFun x := (Spec.preimage x.val).hom.toRatAlgHom
  left_inv x := by
    change (Spec.preimage (Spec.map (CommRingCat.ofHom x.toRingHom))).hom.toRatAlgHom = x
    rw [Spec.preimage_map]
    rfl
  right_inv x := Subtype.ext (Spec.map_preimage x.val)

def geometricAction : Absolute →* Equiv.Perm (GeometricPoint E) where
  toFun g := (pointsEquiv E).permCongr (pointsAction E g)
  map_one' := by
    rw [map_one]
    exact Equiv.ext (fun x ↦ (pointsEquiv E).apply_symm_apply x)
  map_mul' g h := by
    rw [map_mul]
    apply Equiv.ext
    intro x
    simp [Equiv.permCongr_apply,Equiv.Perm.mul_apply]

theorem pointsEquiv_action (g : Absolute) (x : Points E) :
    geometricAction E g (pointsEquiv E x) = pointsEquiv E (pointsAction E g x) := by
  change pointsEquiv E (pointsAction E g ((pointsEquiv E).symm (pointsEquiv E x))) = _
  rw [Equiv.symm_apply_apply]

/-- This transported permutation is exactly the geometric Galois action. -/
theorem geometricAction_apply (g : Absolute) (x : GeometricPoint E) :
    (geometricAction E g x).val =
      Spec.map (CommRingCat.ofHom g.toAlgHom.toRingHom) ≫ x.val := by
  obtain ⟨y,rfl⟩ := (pointsEquiv E).surjective x
  rw [pointsEquiv_action]
  change Spec.map _ = Spec.map _ ≫ Spec.map (CommRingCat.ofHom y.toRingHom)
  rw [← Spec.map_comp]
  rfl

instance geometricFintype : Fintype (GeometricPoint E) :=
  Fintype.ofEquiv _ (pointsEquiv E)

theorem cubic_geometric_card : Fintype.card (GeometricPoint F) = 3 := by
  rw [← Fintype.card_congr (pointsEquiv F),AlgHom.card,CubicField.degree]

/-- Pullback along the equivalence on points preserves the representation. -/
def hZeroEquiv (k : Type*) [Field k] :
    (hZero k (geometricAction E)).Equiv (hZero k (pointsAction E)) := by
  let e : (GeometricPoint E → k) ≃ₗ[k] (Points E → k) :=
    { toFun := fun f ↦ f ∘ pointsEquiv E
      invFun := fun f ↦ f ∘ (pointsEquiv E).symm
      left_inv := fun f ↦ funext fun x ↦ congrArg f ((pointsEquiv E).apply_symm_apply x)
      right_inv := fun f ↦ funext fun x ↦ congrArg f ((pointsEquiv E).symm_apply_apply x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact .mk e fun g ↦ LinearMap.ext (fun f ↦ funext fun x ↦
    congrArg f (pointsEquiv_action E g⁻¹ x))

end
end Level23.ArtinMotive.Geometry
