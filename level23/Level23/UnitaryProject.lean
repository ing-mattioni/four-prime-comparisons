module
public import Level23.UnitaryLocal

/-! Local irreducibility by orthogonal projection in the global Hilbert space. -/
@[expose] public section
open UpperHalfPlane
namespace Level23.Adelic.Automorphic.Form
noncomputable section
variable (B : Form) (S : Subgroup (G A))

theorem vector_level (k : K1) : B.π (inc k) B.vector = B.vector :=
  B.vector_spec.level (inc k) (arch_join 1 k) (by
    change finitePart (join 1 k) ∈ K1
    rw [finite_join]
    exact k.property)

theorem scalar_complement (k l : K1)
    (hc : ∀ s ∈ S, Commute s ((inc l)⁻¹ * inc k)) (v : B.H) (hv : v ∈ B.localSpace S) :
    B.π (inc k) v = B.π (inc l) v := by
  have he : B.π ((inc l)⁻¹ * inc k) B.vector = (1 : ℂ) • B.vector := by
    rw [mul_act,vector_level,one_smul]
    conv_lhs => arg 2; rw [← B.vector_level l]
    rw [← mul_act,inv_mul_cancel,map_one]
    rfl
  have H := B.centralizer_scalar S _ hc _ he v hv
  rw [one_smul] at H
  have H' := congrArg (B.π (inc l)) H
  rwa [← mul_act,mul_inv_cancel_left] at H'

theorem scalar_projection (h : B.SimpleType) (hs : LocalSupport S)
    (W : Submodule ℂ B.H) [W.HasOrthogonalProjection]
    (hw : B.Stable S W) (hsub : W ≤ B.localSpace S)
    (x : G A) (hx : ∀ s ∈ S, Commute s x) :
    ∃ c : ℂ, W.starProjection (B.π x B.vector) = c • B.vector := by
  apply h
  · intro k
    obtain ⟨l,hl,hc⟩ := hs.split k
    rw [B.scalar_complement S k l hc _ (hsub (W.starProjection_apply_mem _)),
      ← B.local_projection S W hw _ hl,← mul_act,(hx _ hl).eq,mul_act,vector_level]
  · intro k hp hk
    rcases hs.real k with hm|hc
    · rw [← B.local_projection S W hw _ hm,← mul_act,(hx _ hm).eq,mul_act,
        B.vector_spec.weight _ hp hk,map_smul,map_smul]
    · exact B.centralizer_scalar S _ hc _ (B.vector_spec.weight k hp hk)
        _ (hsub (W.starProjection_apply_mem _))

/-- Closed invariant subspaces in a single local cyclic factor are
exactly zero and the whole local factor. -/
theorem local_irreducible (h : B.SimpleType) (hs : LocalSupport S)
    (W : Submodule ℂ B.H) (hc : IsClosed (W : Set B.H)) (hw : B.Stable S W)
    (hsub : W ≤ B.localSpace S) : W = ⊥ ∨ W = B.localSpace S := by
  let _ : CompleteSpace W := hc.completeSpace_coe
  obtain ⟨a,ha⟩ := B.scalar_projection S h hs W hw hsub 1 (fun s _ => Commute.one_right s)
  rw [map_one] at ha
  change W.starProjection B.vector = a • B.vector at ha
  by_cases hn : a = 0
  · left
    rw [hn,zero_smul] at ha
    have he : B.localSpace S ≤ W.starProjection.ker := by
      refine B.local_minimal S _ W.starProjection.isClosed_ker ?_
      intro g hg
      change W.starProjection (B.π g B.vector) = 0
      rw [B.local_projection S W hw g hg,ha,map_zero]
    apply bot_unique
    intro v hv
    have hz : W.starProjection v = 0 := he (hsub hv)
    exact (Submodule.mem_bot ℂ).mpr
      ((W.starProjection_mem_subspace_eq_self ⟨v,hv⟩).symm.trans hz)
  · right
    have hm := W.starProjection_apply_mem B.vector
    rw [ha] at hm
    have hv : B.vector ∈ W := by simpa [smul_smul,hn] using W.smul_mem a⁻¹ hm
    exact le_antisymm hsub (B.local_minimal S W hc (fun g hg => hw _ hg _ hv))

end
end Level23.Adelic.Automorphic.Form
