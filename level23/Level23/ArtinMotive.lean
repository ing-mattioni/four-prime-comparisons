module

public import Level23.Absolute
public import Level23.CubicField
public import Level23.MotiveSimple

/-!
# The Artin summand cut out by the cubic field

In the finite G-set description of Artin motives, the geometric points of
Spec E for a number field E are its embeddings into an algebraic closure.
We use this actual Galois set, and the degree-zero rational correspondence
complementary to the invariant constants. Its complex realization is shown
equivalent to the previously constructed absolute Galois representation.
-/

@[expose] public section

namespace Level23.ArtinMotive
noncomputable section

open Artin CubicField NumberField Polynomial OMA.S_mo_317088

/-- Geometric points of a finite field extension of the rationals. -/
abbrev Points (E : Type*) [Field E] [NumberField E] := E →ₐ[ℚ] AlgebraicClosure ℚ

instance points_nonempty (E : Type*) [Field E] [NumberField E] : Nonempty (Points E) :=
  ⟨IsAlgClosed.lift⟩

/-- Postcomposition by absolute Galois automorphisms. -/
def pointsAction (E : Type*) [Field E] [NumberField E] :
    Absolute →* Equiv.Perm (Points E) where
  toFun g :=
    { toFun := fun x ↦ g.toAlgHom.comp x
      invFun := fun x ↦ g.symm.toAlgHom.comp x
      left_inv := by
        intro x
        apply AlgHom.ext
        exact fun a ↦ g.symm_apply_apply (x a)
      right_inv := by
        intro x
        apply AlgHom.ext
        exact fun a ↦ g.apply_symm_apply (x a) }
  map_one' := by
    apply Equiv.ext
    intro x
    apply AlgHom.ext
    exact fun _ ↦ rfl
  map_mul' := by
    intro g h
    apply Equiv.ext
    intro x
    apply AlgHom.ext
    exact fun _ ↦ rfl

/-- Pullback of functions on geometric points along the map induced by a
field embedding. Restriction of points reverses direction once. -/
def fieldMap (k : Type*) [Field k] [CharZero k] {E L : Type*}
    [Field E] [Field L] [NumberField E] [NumberField L] (e : E →ₐ[ℚ] L) :
    (reduced k (pointsAction E)).IntertwiningMap (reduced k (pointsAction L)) :=
  pullEquivariant k _ _ (fun x ↦ x.comp e) (fun _ _ ↦ rfl)

/-- The three geometric points are determined by the image of the root. -/
def point (i : Fin 3) : Points F :=
  AdjoinRoot.liftAlgHom cubic (Algebra.ofId ℚ (AlgebraicClosure ℚ)) (embedding (roots i)) (by
    change aeval (embedding (roots i)) cubic = 0
    simpa [cubic] using congrArg embedding (Artin.root_eq i))

theorem point_root (i : Fin 3) :
    point i (AdjoinRoot.root cubic) = embedding (roots i) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

def points : Fin 3 ≃ Points F := by
  refine Equiv.ofBijective point ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · intro i j h
    apply roots.injective
    apply Subtype.ext
    apply embedding.injective
    change embedding (roots i) = embedding (roots j)
    rw [← point_root, ← point_root, h]
  · rw [Fintype.card_fin, AlgHom.card, CubicField.degree]

theorem points_action (g : Absolute) (i : Fin 3) :
    pointsAction F g (points i) = points (perm (restriction g) i) := by
  apply AdjoinRoot.algHom_ext
  change g (point i (AdjoinRoot.root cubic)) =
    point (perm (restriction g) i) (AdjoinRoot.root cubic)
  rw [point_root, point_root]
  have hr : (roots (perm (restriction g) i) : K) = restriction g (roots i) :=
    congrArg (fun x : 𝓞 K ↦ (x : K)) (root_action (restriction g) i)
  rw [hr]
  let : Algebra K (AlgebraicClosure ℚ) := embedding.toAlgebra
  exact (AlgEquiv.restrictNormal_commutes g K (roots i)).symm

/-- The nonconstant Artin summand of the actual cubic field. -/
def cubicMotive : Summand (pointsAction F) :=
  reducedMotive (pointsAction F)

theorem cubicMotive_matrix [DecidableEq (Points F)] (x y : Points F) :
    LinearMap.toMatrix' cubicMotive.operator x y =
      (if x = y then 1 else 0) - (1:ℚ)/3 := by
  change LinearMap.toMatrix' (projector ℚ (Points F)) x y = _
  rw [projector_matrix, AlgHom.card, CubicField.degree]
  norm_num

theorem cubicMotive_realization (k : Type*) [Field k] [CharZero k] [DecidableEq (Points F)] :
    LinearMap.range (Matrix.toLin'
      ((LinearMap.toMatrix' cubicMotive.operator).map (algebraMap ℚ k))) =
        augmentation k (Points F) :=
  projector_scalar_extension_image k _

theorem cubic_dimension (k : Type*) [Field k] [CharZero k] :
    Module.finrank k (augmentation k (Points F)) = 2 := by
  have h := dimension k (Points F)
  rw [AlgHom.card, CubicField.degree] at h
  omega

variable {X : Type*} [Fintype X]

private theorem sum_three {k : Type*} [Field k] (e : Fin 3 ≃ X)
    (f : augmentation k X) : f.val (e 0) + f.val (e 1) + f.val (e 2) = 0 := by
  rw [← Fin.sum_univ_three (fun i ↦ f.val (e i)), Equiv.sum_comp e f.val]
  exact f.property

/-- Coordinates in the basis e₀−e₂, e₁−e₂ of the reduced permutation module. -/
def coordinates (k : Type*) [Field k] (e : Fin 3 ≃ X) :
    augmentation k X ≃ₗ[k] (Fin 2 → k) where
  toFun f i := f.val (e i.castSucc)
  invFun v := ⟨fun x ↦ ![v 0, v 1, -(v 0 + v 1)] (e.symm x), by
    rw [mem_augmentation, ← Equiv.sum_comp e, Fin.sum_univ_three]
    simp⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    obtain ⟨i, rfl⟩ := e.surjective x
    have hs := sum_three e f
    fin_cases i <;> simp
    linear_combination -hs
  right_inv v := by
    ext i
    fin_cases i <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem matrix_on_triple (s : Artin.S) (v : Fin 3 → ℂ)
    (hv : v 0 + v 1 + v 2 = 0) (i : Fin 2) :
    ((std s).map (Int.castRingHom ℂ)).mulVec (fun j ↦ v j.castSucc) i =
      v (s.symm i.castSucc) := by
  have h (j : Fin 3) : s j = i.castSucc ↔ j = s.symm i.castSucc :=
    s.eq_symm_apply.symm
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, std_apply, h]
  generalize s.symm i.castSucc = l
  fin_cases l <;> norm_num
  linear_combination -hv

/-- The complex image of the projector is the existing irreducible Artin
representation, with its given absolute Galois action. -/
def cubic_equivalence : (reduced ℂ (pointsAction F)).Equiv absoluteRho :=
  .mk (coordinates ℂ points) fun g ↦ by
    apply LinearMap.ext
    intro f
    ext i
    change f.val (pointsAction F g⁻¹ (points i.castSucc)) =
      complexStd (perm.comp restriction) g (fun j ↦ f.val (points j.castSucc)) i
    rw [points_action, complexStd_apply,
      matrix_on_triple _ (fun j ↦ f.val (points j)) (sum_three points f)]
    rw [map_inv, map_inv]
    rfl

/-- The action on geometric points of any number field is continuous for
the discrete topology, by taking the finite intersection of stabilizers. -/
theorem pointsAction_continuous (E : Type*) [Field E] [NumberField E]
    [TopologicalSpace (Equiv.Perm (Points E))] [DiscreteTopology (Equiv.Perm (Points E))] :
    Continuous (pointsAction E) := by
  apply continuous_of_continuousAt_one (pointsAction E)
  apply continuousAt_def.mpr
  intro N hN
  rw [map_one] at hN
  have hf : ∀ᶠ g : Absolute in nhds 1, ∀ x : Points E, pointsAction E g x = x := by
    apply Filter.eventually_all.mpr
    intro x
    rw [Filter.Eventually, krullTopology_mem_nhds_one_iff]
    refine ⟨x.fieldRange, Module.Finite.equiv x.equivFieldRange.toLinearEquiv, ?_⟩
    intro g hg
    apply AlgHom.ext
    intro a
    exact hg ⟨x a, a, rfl⟩
  apply Filter.mem_of_superset hf
  intro g hg
  change pointsAction E g ∈ N
  rw [show pointsAction E g = 1 from Equiv.ext hg]
  exact mem_of_mem_nhds hN

theorem realization_continuous (E k : Type*) [Field E] [NumberField E] [Field k]
    [TopologicalSpace (Module.End k (augmentation k (Points E)))] :
    Continuous (reduced k (pointsAction E)) := by
  let : TopologicalSpace (Equiv.Perm (Points E)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Points E)) := ⟨rfl⟩
  let π := reduced k (MonoidHom.id (Equiv.Perm (Points E)))
  exact (continuous_of_discreteTopology : Continuous π).comp (pointsAction_continuous E)

theorem realization_finite (E k : Type*) [Field E] [NumberField E] [Field k] :
    (Set.range (reduced k (pointsAction E))).Finite := by
  let π := reduced k (MonoidHom.id (Equiv.Perm (Points E)))
  apply (Set.finite_range π).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨pointsAction E g, rfl⟩

/-- All six permutations of the three geometric points occur. -/
theorem points_surjective : Function.Surjective (pointsAction F) := by
  intro s
  obtain ⟨g,hg⟩ := perm_bij.2 (points.symm.permCongr s)
  obtain ⟨σ,rfl⟩ := restriction_surjective g
  refine ⟨σ, Equiv.ext fun x ↦ ?_⟩
  obtain ⟨i,rfl⟩ := points.surjective x
  rw [points_action, hg]
  exact points.apply_symm_apply _

theorem cubic_irreducible (k : Type*) [Field k] [CharZero k] :
    (reduced k (pointsAction F)).IsIrreducible := by
  have : Nontrivial (Points F) := ⟨points 0, points 1, points.injective.ne (by decide)⟩
  exact full_symmetric_irreducible points_surjective

/-- The permutation representation on all three embeddings splits as
the trivial representation plus the existing absolute Artin representation. -/
def cubic_hZero : (hZero ℂ (pointsAction F)).Equiv
    ((Representation.trivial ℂ Absolute ℂ).prod absoluteRho) :=
  (decomposition ℂ (pointsAction F)).trans <|
    .mk ((LinearEquiv.refl ℂ ℂ).prodCongr cubic_equivalence.toLinearEquiv) fun g ↦ by
      apply LinearMap.ext
      intro v
      exact Prod.ext rfl (LinearMap.congr_fun (cubic_equivalence.isIntertwining' g) v.2)

end
end Level23.ArtinMotive
