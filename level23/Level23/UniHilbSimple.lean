module
public import Level23.UniHilbSlot

/-! An irreducibility criterion for the cyclic component cut out by a subgroup. -/
@[expose] public section
namespace Level23.Adelic.Uniform.Form
noncomputable section

variable {D : Datum} (B : Form D) {Γ : Type} [Group Γ] (ι : Γ →* G A)

theorem sub_projection (W : Submodule ℂ (B.subspace ι)) [W.HasOrthogonalProjection]
    (hw : ∀ g, ∀ v ∈ W, B.subaction ι g v ∈ W) (g : Γ) (v : B.subspace ι) :
    W.starProjection (B.subaction ι g v) = B.subaction ι g (W.starProjection v) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hw _ _ (W.starProjection_apply_mem _)
  · intro w h
    let u := B.subaction ι g⁻¹ w
    have hu : u ∈ W := hw _ _ h
    have he : B.subaction ι g u = w := by
      change (B.subaction ι g * B.subaction ι g⁻¹) w = _
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    rw [← he,← map_sub,LinearIsometryEquiv.inner_map_map]
    exact Submodule.starProjection_inner_eq_zero _ _ hu

theorem sub_simple
    (hs : ∀ T : (B.subspace ι) →L[ℂ] (B.subspace ι),
      (∀ g v, T (B.subaction ι g v) = B.subaction ι g (T v)) →
      ∃ a : ℂ, T (B.unit ι) = a • B.unit ι)
    (W : Submodule ℂ (B.subspace ι)) (hc : IsClosed (W : Set (B.subspace ι)))
    (hw : ∀ g, ∀ v ∈ W, B.subaction ι g v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let _ : CompleteSpace W := hc.completeSpace_coe
  have hp := B.sub_projection ι W hw
  obtain ⟨a,ha⟩ := hs _ hp
  by_cases h : a = 0
  · left
    have hz : W.starProjection.ker = ⊤ := by
      apply B.sub_total ι _ W.starProjection.isClosed_ker
      intro g
      change W.starProjection (B.subaction ι g (B.unit ι)) = 0
      rw [hp,ha,h,zero_smul,map_zero]
    apply bot_unique
    intro v hv
    have he : W.starProjection v = 0 := by
      change v ∈ W.starProjection.ker
      rw [hz]
      exact Submodule.mem_top
    exact (Submodule.mem_bot ℂ).mpr ((W.starProjection_mem_subspace_eq_self ⟨v,hv⟩).symm.trans he)
  · right
    have hm := W.starProjection_apply_mem (B.unit ι)
    rw [ha] at hm
    have hv : B.unit ι ∈ W := by simpa [smul_smul,h] using W.smul_mem a⁻¹ hm
    exact B.sub_total ι W hc (fun g => hw _ _ hv)

end
end Level23.Adelic.Uniform.Form
