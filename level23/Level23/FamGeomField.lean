module
public import Level23.OddFamily
public import Level23.HZeroSchemeProjective

/-!
# Geometric and arithmetic labellings for all odd cubic parameters

The root labels used here are those of the arithmetic representation
`CubicFamily.rep`.  We construct the normal quotient and its comparison
with the actual embeddings of the cubic field, including the coordinates
of the reduced action. This generalizes the constructions in ArtinMotive.
-/
@[expose] public section

namespace Level23.Artin.CubicFamily.Geom
noncomputable section

open ArtinMotive ArtinMotive.Geometry Polynomial NumberField
variable (m : Parameter)

instance irr : Fact (Irreducible (poly m)) := ⟨irreducible m⟩

abbrev F := AdjoinRoot (poly m)

theorem finrank : Module.finrank ℚ (F m) = 3 :=
  (AdjoinRoot.powerBasis (irreducible m).ne_zero).finrank.trans (deg m)

def embed : L m →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift

local instance : Algebra (L m) (AlgebraicClosure ℚ) := (embed m).toAlgebra

def restrict : Absolute →* Gal(L m/ℚ) := AlgEquiv.restrictNormalHom (L m)

theorem restrict_surjective : Function.Surjective (restrict m) :=
  AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L m) (AlgebraicClosure ℚ)

theorem restrict_continuous : Continuous (restrict m) := by
  apply continuous_of_continuousAt_one (restrict m)
  apply continuousAt_def.mpr
  intro N hN
  rw [map_one] at hN
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨(embed m).fieldRange, Module.Finite.equiv (embed m).equivFieldRange.toLinearEquiv, ?_⟩
  intro σ hσ
  have he : restrict m σ = 1 := by
    apply AlgEquiv.ext
    intro x
    apply (algebraMap (L m) (AlgebraicClosure ℚ)).injective
    refine (AlgEquiv.restrictNormal_commutes σ (L m) x).trans ?_
    exact hσ ⟨embed m x, x, rfl⟩
  change restrict m σ ∈ N
  rw [he]
  exact mem_of_mem_nhds hN

def point (i : Fin 3) : Points (F m) :=
  AdjoinRoot.liftAlgHom (poly m) (Algebra.ofId ℚ (AlgebraicClosure ℚ))
    (embed m (labels m i)) (by
      change aeval (embed m (labels m i)) (poly m) = 0
      simpa [poly] using congrArg (embed m) (equation m i))

theorem point_root (i : Fin 3) :
    point m i (AdjoinRoot.root (poly m)) = embed m (labels m i) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

def points : Fin 3 ≃ Points (F m) := by
  refine Equiv.ofBijective (point m) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · intro i j h
    apply (labels m).injective
    apply Subtype.ext
    apply (embed m).injective
    change embed m (labels m i) = embed m (labels m j)
    rw [← point_root, ← point_root, h]
  · rw [Fintype.card_fin, AlgHom.card, finrank]

theorem points_action (g : Absolute) (i : Fin 3) :
    pointsAction (F m) g (points m i) = points m (action m (restrict m g) i) := by
  apply AdjoinRoot.algHom_ext
  change g (point m i (AdjoinRoot.root (poly m))) =
    point m (action m (restrict m g) i) (AdjoinRoot.root (poly m))
  rw [point_root, point_root]
  have hr : (labels m (action m (restrict m g) i) : L m) = restrict m g (labels m i) :=
    congrArg (fun x : 𝓞 (L m) ↦ (x : L m)) (r_action m (restrict m g) i)
  rw [hr]
  exact (AlgEquiv.restrictNormal_commutes g (L m) (labels m i)).symm

theorem points_surjective : Function.Surjective (pointsAction (F m)) := by
  intro s
  obtain ⟨g,hg⟩ := action_surjective m ((points m).symm.permCongr s)
  obtain ⟨σ,rfl⟩ := restrict_surjective m g
  refine ⟨σ, Equiv.ext fun x ↦ ?_⟩
  obtain ⟨i,rfl⟩ := (points m).surjective x
  rw [points_action, hg]
  exact (points m).apply_symm_apply _

theorem dimension (k : Type*) [Field k] [CharZero k] :
    Module.finrank k (augmentation k (Points (F m))) = 2 := by
  have h := ArtinMotive.dimension k (Points (F m))
  rw [AlgHom.card, finrank] at h
  omega

theorem simple (k : Type*) [Field k] [CharZero k] :
    (ArtinMotive.reduced k (pointsAction (F m))).IsIrreducible := by
  have : Nontrivial (Points (F m)) :=
    ⟨points m 0, points m 1, (points m).injective.ne (by decide)⟩
  exact full_symmetric_irreducible (points_surjective m)

private theorem matrix_on_triple (s : S) (v : Fin 3 → ℂ)
    (hv : v 0 + v 1 + v 2 = 0) (i : Fin 2) :
    ((std s).map (Int.castRingHom ℂ)).mulVec (fun j ↦ v j.castSucc) i =
      v (s.symm i.castSucc) := by
  have h (j : Fin 3) : s j = i.castSucc ↔ j = s.symm i.castSucc :=
    s.eq_symm_apply.symm
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, std_apply, h]
  generalize s.symm i.castSucc = l
  fin_cases l <;> norm_num
  linear_combination -hv

/-- The arithmetic representation is the geometric trace kernel, for the
same labelling used to compute conductors and Frobenius polynomials. -/
def planeEquiv : (ArtinMotive.reduced ℂ (pointsAction (F m))).Equiv ((rep m).comp (restrict m)) :=
  .mk (ArtinMotive.coordinates ℂ (points m)) fun g ↦ by
    apply LinearMap.ext
    intro f
    ext i
    change f.val (pointsAction (F m) g⁻¹ (points m i.castSucc)) =
      complexStd ((action m).comp (restrict m)) g (fun j ↦ f.val (points m j.castSucc)) i
    have hs : f.val (points m 0) + f.val (points m 1) + f.val (points m 2) = 0 := by
      rw [← Fin.sum_univ_three (fun j ↦ f.val (points m j)), Equiv.sum_comp (points m) f.val]
      exact f.property
    rw [points_action, complexStd_apply,
      matrix_on_triple _ (fun j ↦ f.val (points m j)) hs]
    rw [map_inv, map_inv]
    rfl

/-- Direct sum on functions on geometric points of the scheme over ℚ. -/
def hZeroEquivalence : (hZero ℂ (geometricAction (F m))).Equiv
    ((Representation.trivial ℂ Absolute ℂ).prod ((rep m).comp (restrict m))) :=
  ((hZeroEquiv (F m) ℂ).trans (decomposition ℂ (pointsAction (F m)))).trans <|
    .mk ((LinearEquiv.refl ℂ ℂ).prodCongr (planeEquiv m).toLinearEquiv) fun g ↦ by
      apply LinearMap.ext
      intro v
      exact Prod.ext rfl (LinearMap.congr_fun ((planeEquiv m).isIntertwining' g) v.2)

end
end Level23.Artin.CubicFamily.Geom
