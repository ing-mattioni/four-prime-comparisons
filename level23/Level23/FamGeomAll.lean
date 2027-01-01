module
public import Level23.FamGeomScheme
public import Level23.FamGeomSimple

/-!
The uniform theorem for every simple geometric subrepresentation and all
auxiliary coefficient fields. The same rational correspondence works for
complex and ℓ-adic realizations.
-/
@[expose] public section

namespace Level23.Artin.CubicFamily.Geom
noncomputable section

open ArtinMotive ArtinMotive.Geometry ArtinMotive.FullSymmetric
local notation "Qbar" => AlgebraicClosure ℚ
variable (m : Parameter)

instance point_nontrivial : Nontrivial (Points (F m)) :=
  ⟨points m 0, points m 1, (points m).injective.ne (by decide)⟩

variable (W : Subrepresentation (hZero Qbar (geometricAction (F m))))

def pullback : Subrepresentation (hZero Qbar (pointsAction (F m))) where
  toSubmodule := W.toSubmodule.comap (hZeroEquiv (F m) Qbar).symm.toLinearEquiv.toLinearMap
  apply_mem_toSubmodule g := by
    intro x hx
    change (hZeroEquiv (F m) Qbar).symm.toIntertwiningMap (hZero Qbar (pointsAction (F m)) g x) ∈ W.toSubmodule
    rw [(hZeroEquiv (F m) Qbar).symm.toIntertwiningMap.isIntertwining]
    exact W.apply_mem_toSubmodule g hx

def pullbackEquiv : W.toRepresentation.Equiv (pullback m W).toRepresentation := by
  let e := hZeroEquiv (F m) Qbar
  let l : W.toSubmodule ≃ₗ[Qbar] (pullback m W).toSubmodule :=
    { toFun := fun x ↦ ⟨e x.val,show e.symm (e x.val) ∈ W.toSubmodule by
        rw [e.symm_apply_apply]
        exact x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val,y.property⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x y ↦ Subtype.ext (e.toLinearEquiv.map_add x.val y.val)
      map_smul' := fun a x ↦ Subtype.ext (e.toLinearEquiv.map_smul a x.val) }
  exact .mk l fun g ↦ LinearMap.ext (fun x ↦
    Subtype.ext (LinearMap.congr_fun (e.isIntertwining' g) x.val))

/-- Descent holds for every subspace, even if it is reducible. -/
theorem geometric_descent : ∃! P : Summand (pointsAction (F m)),
    realize Qbar P (points_surjective m) = pullback m W := by
  obtain ⟨P,hP,hu⟩ := subspace_descent (points_surjective m) (pullback m W)
  exact ⟨P,Subrepresentation.toSubmodule_injective hP,
    fun Q h ↦ hu Q (congrArg Subrepresentation.toSubmodule h)⟩

variable (P : Summand (pointsAction (F m))) (k : Type*) [Field k] [CharZero k]

abbrev realized := realize k P (points_surjective m)

theorem action_finite : (Set.range (realized m P k).toRepresentation).Finite := by
  let φ := (realized m P k).toRepresentation
  let s := Function.surjInv (points_surjective m)
  have he (g : Absolute) : φ g = φ (s ((pointsAction (F m)) g)) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext y
    change x.val ((pointsAction (F m)) g⁻¹ y) = x.val ((pointsAction (F m)) (s ((pointsAction (F m)) g))⁻¹ y)
    rw [map_inv,map_inv,show (pointsAction (F m)) (s ((pointsAction (F m)) g)) = (pointsAction (F m)) g from Function.surjInv_eq (points_surjective m) _]
  exact (Set.finite_range (φ ∘ s)).subset (by rintro _ ⟨g,rfl⟩; exact ⟨(pointsAction (F m)) g,(he g).symm⟩)

theorem continuous_realized
    [TopologicalSpace (Module.End k (realized m P k).toSubmodule)] :
    Continuous (realized m P k).toRepresentation := by
  let φ := (realized m P k).toRepresentation
  let s := Function.surjInv (points_surjective m)
  have he : φ = (φ ∘ s) ∘ (pointsAction (F m)) := by
    funext g
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext y
    change x.val ((pointsAction (F m)) g⁻¹ y) = x.val ((pointsAction (F m)) (s ((pointsAction (F m)) g))⁻¹ y)
    rw [map_inv,map_inv,show (pointsAction (F m)) (s ((pointsAction (F m)) g)) = (pointsAction (F m)) g from Function.surjInv_eq (points_surjective m) _]
  let : TopologicalSpace (Equiv.Perm (Points (F m))) := ⊥
  have : DiscreteTopology (Equiv.Perm (Points (F m))) := ⟨rfl⟩
  change Continuous φ
  rw [he]
  exact (continuous_of_discreteTopology : Continuous (φ ∘ s)).comp (pointsAction_continuous _)

theorem rank_line : Module.finrank k (cut (pointsAction (F m)) k .constants).toSubmodule = 1 :=
  (trivialEquiv (pointsAction (F m)) k).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)

theorem rank_plane : Module.finrank k (cut (pointsAction (F m)) k .reduced).toSubmodule = 2 :=
  (reducedEquiv (pointsAction (F m)) k).toLinearEquiv.finrank_eq.trans (dimension m k)

theorem simple_rank (h : (realized m P Qbar).toRepresentation.IsIrreducible) :
    Module.finrank k (realized m P k).toSubmodule =
      Module.finrank Qbar (realized m P Qbar).toSubmodule := by
  obtain ⟨d,rfl⟩ := rational_classify (points_surjective m) P
  unfold realized at *
  rw [realize_rational,simple_iff Qbar (points_surjective m)] at h
  rw [realize_rational,realize_rational]
  rcases h with rfl|rfl
  · rw [rank_line,rank_line]
  · rw [rank_plane,rank_plane]

/-- Comparison with the trivial character or with the induced arithmetic
representation of the normal closure, using the original root labels. -/
def ComplexComparison : Prop :=
  (Module.finrank Qbar W.toSubmodule = 1 ∧ P = rational (pointsAction (F m)) .constants ∧
    Nonempty ((realized m P ℂ).toRepresentation.Equiv (Representation.trivial ℂ Absolute ℂ))) ∨
  (Module.finrank Qbar W.toSubmodule = 2 ∧ P = rational (pointsAction (F m)) .reduced ∧
    Nonempty ((realized m P ℂ).toRepresentation.Equiv ((rep m).comp (restrict m))))

theorem complex_comparison (h : (realized m P Qbar).toRepresentation.IsIrreducible)
    (hw : realized m P Qbar = pullback m W) : ComplexComparison m W P := by
  have hr := (pullbackEquiv m W).toLinearEquiv.finrank_eq
  rw [← hw] at hr
  obtain ⟨d,rfl⟩ := rational_classify (points_surjective m) P
  unfold ComplexComparison
  unfold realized at *
  rw [realize_rational,simple_iff Qbar (points_surjective m)] at h
  rw [realize_rational] at hr
  rw [realize_rational]
  rcases h with rfl|rfl
  · exact Or.inl ⟨hr.trans (rank_line m Qbar),rfl,⟨trivialEquiv (pointsAction (F m)) ℂ⟩⟩
  · exact Or.inr ⟨hr.trans (rank_plane m Qbar),rfl,
      ⟨(reducedEquiv (pointsAction (F m)) ℂ).trans (planeEquiv m)⟩⟩

abbrev Adic (ℓ : ℕ) [Fact ℓ.Prime] := AlgebraicClosure ℚ_[ℓ]

structure Corresponds : Prop where
  image : realized m P Qbar = pullback m W
  equiv : Nonempty (W.toRepresentation.Equiv (realized m P Qbar).toRepresentation)
  complex : ComplexComparison m W P
  simple : ∀ (k : Type) [Field k] [CharZero k],
    (realized m P k).toRepresentation.IsIrreducible
  adic : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    (realized m P (Adic ℓ)).toRepresentation.IsIrreducible ∧
    Module.finrank (Adic ℓ) (realized m P (Adic ℓ)).toSubmodule =
      Module.finrank Qbar W.toSubmodule ∧
    (Set.range (realized m P (Adic ℓ)).toRepresentation).Finite ∧
    ∀ _ : TopologicalSpace (Module.End (Adic ℓ) (realized m P (Adic ℓ)).toSubmodule),
      Continuous (realized m P (Adic ℓ)).toRepresentation

def AllRealizations : Prop := ∀ W : Subrepresentation (hZero Qbar (geometricAction (F m))),
    W.toRepresentation.IsIrreducible → ∃! P : Summand (pointsAction (F m)), Corresponds m W P

theorem realizations : AllRealizations m := by
  intro W hs
  obtain ⟨P,hP,hu⟩ := geometric_descent m W
  have e := pullbackEquiv m W
  rw [← hP] at e
  have hp := (CubicProjector.equiv_simple e).mp hs
  have ht (K : Type) [Field K] [CharZero K] : (realized m P K).toRepresentation.IsIrreducible :=
    (independence Qbar (points_surjective m) P K).mp hp
  refine ⟨P,⟨hP,⟨e⟩,complex_comparison m W P hp hP,ht,?_⟩, fun Q hQ ↦ hu Q hQ.image⟩
  intro ℓ hℓ
  exact ⟨ht _, (simple_rank m P (Adic ℓ) hp).trans e.toLinearEquiv.finrank_eq.symm,
    action_finite _ _ _, fun _ ↦ continuous_realized _ _ _⟩

end
end Level23.Artin.CubicFamily.Geom
