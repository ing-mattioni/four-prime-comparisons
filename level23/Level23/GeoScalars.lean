module
public import Level23.FamGeomAll

/-! Extension of an actual geometric subrepresentation along an arbitrary
embedding of coefficient fields. A rational correspondence works for every
embedding, with no choice of basis on the subrepresentation. -/
@[expose] public section
open scoped Classical
namespace Level23.ArtinMotive
noncomputable section
open FullSymmetric
variable {Γ X k K : Type*} [Group Γ] [Field k] [Field K]
  {σ : Γ →* Equiv.Perm X}

def changeCoeffs (W : Subrepresentation (hZero k σ)) (ι : k →+* K) :
    Subrepresentation (hZero K σ) where
  toSubmodule := Submodule.span K (Set.range fun f : W.toSubmodule => ι ∘ f.val)
  apply_mem_toSubmodule g := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f,rfl⟩ := hy
      exact Submodule.subset_span ⟨⟨_,W.apply_mem_toSubmodule g f.property⟩,rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

variable [Fintype X] [CharZero k] [CharZero K]

theorem scalar_natural (ι : k →+* K) (T : Module.End ℚ (X → ℚ)) (f : X → k) :
    ι ∘ (scalar k T f) = scalar K T (ι ∘ f) := by
  ext i
  simp [scalar,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Matrix.map_apply]

theorem change_range (T : Module.End ℚ (X → ℚ)) (W : Subrepresentation (hZero k σ))
    (hw : W.toSubmodule = LinearMap.range (scalar k T)) (ι : k →+* K) :
    (changeCoeffs W ι).toSubmodule = LinearMap.range (scalar K T) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have hh := hw.le x.property
    obtain ⟨y,hy⟩ := hh
    exact ⟨ι ∘ y,(scalar_natural ι T y).symm.trans (congrArg (ι ∘ ·) hy)⟩
  · rw [scalar,Matrix.range_toLin']
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    let x := ((LinearMap.toMatrix' T).map (algebraMap ℚ k)).col j
    have hx : x ∈ W.toSubmodule := by
      rw [hw,scalar,Matrix.range_toLin']
      exact Submodule.subset_span (Set.mem_range_self j)
    apply Submodule.subset_span
    refine ⟨⟨x,hx⟩,?_⟩
    ext i
    simp [x,Matrix.col,Matrix.map_apply]

theorem change_image {σ : Artin.Absolute →* Equiv.Perm X} [Nontrivial X] (P : Summand σ) (hs : Function.Surjective σ) (ι : k →+* K) :
    changeCoeffs (realize k P hs) ι = realize K P hs :=
  Subrepresentation.toSubmodule_injective (change_range P.operator _ rfl ι)

end
end Level23.ArtinMotive

namespace Level23.Artin.CubicFamily.Geom
noncomputable section
open ArtinMotive ArtinMotive.Geometry ArtinMotive.FullSymmetric
local notation "Qbar" => AlgebraicClosure ℚ

variable (m : Parameter)
abbrev Subobject := Subrepresentation (hZero Qbar (geometricAction (F m)))
abbrev Projector := Summand (pointsAction (F m))

variable (W : Subobject m) {K : Type} [Field K] (ι : Qbar →+* K)

theorem pullback_extension :
    Submodule.map (hZeroEquiv (F m) K).toLinearEquiv.toLinearMap (changeCoeffs W ι).toSubmodule =
      (changeCoeffs (pullback m W) ι).toSubmodule := by
  unfold changeCoeffs
  dsimp only
  rw [Submodule.map_span,← Set.range_comp]
  apply congrArg (Submodule.span K)
  ext x
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨pullbackEquiv m W f,rfl⟩
  rintro ⟨g,rfl⟩
  obtain ⟨f,rfl⟩ := (pullbackEquiv m W).toLinearEquiv.surjective g
  exact ⟨f,rfl⟩

def changeEquiv :
    (changeCoeffs W ι).toRepresentation.Equiv (changeCoeffs (pullback m W) ι).toRepresentation := by
  let e := hZeroEquiv (F m) K
  let U := (changeCoeffs W ι).toSubmodule
  let V := (changeCoeffs (pullback m W) ι).toSubmodule
  have he : Submodule.map e.toLinearEquiv.toLinearMap U = V := pullback_extension m W ι
  let l : U ≃ₗ[K] V :=
    { toFun := fun x => ⟨e x.val,he ▸ Submodule.mem_map_of_mem x.property⟩
      invFun := fun y => ⟨e.symm y.val,by
        have h := he.ge y.property
        obtain ⟨x,hx,h⟩ := h
        change e x = y.val at h
        rw [← h,e.symm_apply_apply]
        exact hx⟩
      left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (e.apply_symm_apply _)
      map_add' := fun x y => Subtype.ext (e.toLinearEquiv.map_add x.val y.val)
      map_smul' := fun c x => Subtype.ext (e.toLinearEquiv.map_smul c x.val) }
  exact .mk l fun g => LinearMap.ext (fun x =>
    Subtype.ext (LinearMap.congr_fun (e.isIntertwining' g) x.val))

variable [CharZero K]
theorem images (P : Projector m) (hp : Corresponds m W P) :
    changeCoeffs (pullback m W) ι = realized m P K := by
  rw [← hp.image]
  exact change_image P (points_surjective m) ι

theorem geometric_extension (P : Projector m) (hp : Corresponds m W P) :
    Nonempty ((changeCoeffs W ι).toRepresentation.Equiv (realized m P K).toRepresentation) := by
  rw [← images m W ι P hp]
  exact ⟨changeEquiv m W ι⟩

end
end Level23.Artin.CubicFamily.Geom
