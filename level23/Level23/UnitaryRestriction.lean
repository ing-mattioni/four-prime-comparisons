module
public import Level23.UnitaryPlaces

/-!
The actual local Hilbert representations, on the closed cyclic subspaces
for embeddings of the local groups.
-/
@[expose] public section
namespace Level23.Adelic.Automorphic.Form
noncomputable section

variable (B : Form) {Γ : Type} [Group Γ] (i : Γ →* G A)

instance local_complete (S : Subgroup (G A)) : CompleteSpace (B.localSpace S) :=
  (B.local_closed S).completeSpace_coe

def restrictIso (g : Γ) : B.localSpace i.range ≃ₗᵢ[ℂ] B.localSpace i.range where
  toFun x := ⟨B.π (i g) x.val,B.local_stable i.range _ ⟨g,rfl⟩ _ x.property⟩
  invFun x := ⟨B.π (i g⁻¹) x.val,B.local_stable i.range _ ⟨g⁻¹,rfl⟩ _ x.property⟩
  left_inv x := by
    apply Subtype.ext
    change B.π (i g⁻¹) (B.π (i g) x.val) = x.val
    rw [← B.mul_act,← map_mul,inv_mul_cancel,map_one,map_one]
    rfl
  right_inv x := by
    apply Subtype.ext
    change B.π (i g) (B.π (i g⁻¹) x.val) = x.val
    rw [← B.mul_act,← map_mul,mul_inv_cancel,map_one,map_one]
    rfl
  map_add' x y := Subtype.ext (map_add (B.π (i g)) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (B.π (i g)) c x.val)
  norm_map' x := (B.π (i g)).norm_map x.val

def restrictedRep : Γ →* (B.localSpace i.range ≃ₗᵢ[ℂ] B.localSpace i.range) where
  toFun := B.restrictIso i
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    change B.π (i 1) x.val = x.val
    rw [map_one,map_one]
    rfl
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    change B.π (i (g*h)) x.val = B.π (i g) (B.π (i h) x.val)
    rw [map_mul,B.mul_act]

theorem restrictedRep_apply (g : Γ) (x : B.localSpace i.range) :
    (B.restrictedRep i g x).val = B.π (i g) x.val := rfl

theorem restrictedRep_cont [TopologicalSpace Γ] (h : Continuous i) :
    Continuous (fun p : Γ × B.localSpace i.range => B.restrictedRep i p.1 p.2) := by
  apply (B.localSpace i.range).subtypeₗᵢ.isometry.isEmbedding.continuous_iff.mpr
  change Continuous (fun p : Γ × B.localSpace i.range => (B.restrictedRep i p.1 p.2).val)
  simp only [restrictedRep_apply]
  have hc : Continuous (fun p : Γ × B.localSpace i.range => (i p.1,p.2.val)) :=
    (h.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hq := B.joint.comp hc
  exact hq

theorem local_total (W : Submodule ℂ (B.localSpace i.range))
    (hc : IsClosed (W : Set (B.localSpace i.range)))
    (hw : ∀ g, (⟨B.π (i g) B.vector,B.local_contains i.range _ ⟨g,rfl⟩⟩ :
      B.localSpace i.range) ∈ W) : W = ⊤ := by
  let V := B.localSpace i.range
  have hclosed : IsClosed (Submodule.map V.subtype W : Set B.H) :=
    V.subtypeₗᵢ.isometry.isClosedEmbedding.isClosedMap _ hc
  apply Submodule.map_injective_of_injective V.subtype_injective
  rw [Submodule.map_top,Submodule.range_subtype]
  apply le_antisymm
  · rintro _ ⟨v,_,rfl⟩
    exact v.property
  · apply B.local_minimal _ _ hclosed
    rintro _ ⟨g,rfl⟩
    exact ⟨_,hw g,rfl⟩

theorem restrictedRep_simple (h : B.SimpleType) (hs : LocalSupport i.range)
    (W : Submodule ℂ (B.localSpace i.range)) (hc : IsClosed (W : Set (B.localSpace i.range)))
    (hw : ∀ g, ∀ v ∈ W, B.restrictedRep i g v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let V := B.localSpace i.range
  have he : Submodule.map V.subtype ⊤ = V := by
    rw [Submodule.map_top,Submodule.range_subtype]
  have ht : B.Stable i.range (Submodule.map V.subtype W) := by
    rintro _ ⟨g,rfl⟩ _ ⟨v,hv,rfl⟩
    exact ⟨B.restrictedRep i g v,hw g v hv,rfl⟩
  have hclosed : IsClosed (Submodule.map V.subtype W : Set B.H) :=
    V.subtypeₗᵢ.isometry.isClosedEmbedding.isClosedMap _ hc
  have hsub : Submodule.map V.subtype W ≤ B.localSpace i.range :=
    (Submodule.map_mono le_top).trans he.le
  rcases B.local_irreducible i.range h hs _ hclosed ht hsub with h|h
  · left
    apply Submodule.map_injective_of_injective V.subtype_injective
    rwa [Submodule.map_bot]
  · right
    apply Submodule.map_injective_of_injective V.subtype_injective
    exact h.trans he.symm

end
end Level23.Adelic.Automorphic.Form
