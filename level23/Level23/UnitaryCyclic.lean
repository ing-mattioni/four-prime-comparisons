module
public import Level23.UnitaryAction
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! A cyclic unitary representation and its projection criterion for irreducibility. -/
@[expose] public section
open scoped InnerProductSpace
namespace Level23.Adelic.Automorphic.Form
noncomputable section
variable (B : Form)

/-- Membership of the orbit suffices to obtain the whole Hilbert space. -/
theorem cyclic (W : Submodule ℂ B.H) (hc : IsClosed (W : Set B.H))
    (hw : ∀ g, B.π g B.vector ∈ W) : W = ⊤ := by
  apply top_unique
  intro x _
  refine B.dense.induction_on (p := fun v => v ∈ W) x hc ?_
  rintro ⟨f,hf⟩
  change f ∈ Submodule.span ℂ (Set.range fun g => regular g lift) at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g,rfl⟩ := hf
    have := hw g
    rw [π_vector] at this
    exact this
  | zero =>
    change B.embed 0 ∈ W
    rw [map_zero]
    exact W.zero_mem
  | add f h hf hh ih iih =>
    change B.embed ((⟨f,hf⟩ : space) + ⟨h,hh⟩) ∈ W
    rw [map_add]
    exact W.add_mem ih iih
  | smul a f hf ih =>
    change B.embed (a • (⟨f,hf⟩ : space)) ∈ W
    rw [map_smul]
    exact W.smul_mem a ih

def Invariant (W : Submodule ℂ B.H) : Prop :=
  ∀ (g : G A) (v : B.H), v ∈ W → B.π g v ∈ W

def Irreducible : Prop :=
  ∀ W : Submodule ℂ B.H, IsClosed (W : Set B.H) → B.Invariant W → W = ⊥ ∨ W = ⊤

def Commutes (T : B.H →L[ℂ] B.H) : Prop :=
  ∀ (g : G A) (v : B.H), T (B.π g v) = B.π g (T v)

theorem projection_commutes (W : Submodule ℂ B.H) [W.HasOrthogonalProjection]
    (hw : B.Invariant W) : B.Commutes W.starProjection := by
  intro g v
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hw _ _ (W.starProjection_apply_mem _)
  · intro w h
    let u := B.π g⁻¹ w
    have hu : u ∈ W := hw _ _ h
    have he : B.π g u = w := by
      change B.U g (B.U g⁻¹ w) = w
      rw [← U_mul,mul_inv_cancel,U_one]
    rw [← he,← map_sub,LinearIsometryEquiv.inner_map_map]
    exact Submodule.starProjection_inner_eq_zero _ _ hu

/-- Any bounded intertwiner is determined by the image of the cyclic vector. -/
theorem commutes_ext {T S : B.H →L[ℂ] B.H} (ht : B.Commutes T) (hs : B.Commutes S)
    (he : T B.vector = S B.vector) : T = S := by
  let W := (T - S).ker
  have hc : IsClosed (W : Set B.H) := (T - S).isClosed_ker
  have hw : ∀ g, B.π g B.vector ∈ W := by
    intro g
    change T (B.π g B.vector) - S (B.π g B.vector) = 0
    rw [ht,hs,he,sub_self]
  have h := B.cyclic W hc hw
  ext v
  have : v ∈ W := h.symm ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ B.H))
  exact sub_eq_zero.mp this

theorem irreducible_of_commutant
    (hs : ∀ T : B.H →L[ℂ] B.H, B.Commutes T → ∃ a : ℂ, T B.vector = a • B.vector) :
    B.Irreducible := by
  intro W hc hw
  let _ : CompleteSpace W := hc.completeSpace_coe
  have hp := B.projection_commutes W hw
  obtain ⟨a,ha⟩ := hs _ hp
  by_cases h : a = 0
  · left
    have hz : W.starProjection = 0 :=
      B.commutes_ext hp (fun g v => by simp) (by simp [ha,h])
    apply bot_unique
    intro v hv
    have he := W.starProjection_mem_subspace_eq_self ⟨v,hv⟩
    rw [hz] at he
    exact (Submodule.mem_bot ℂ).mpr he.symm
  · right
    have hm := W.starProjection_apply_mem B.vector
    rw [ha] at hm
    have hv : B.vector ∈ W := by simpa [smul_smul,h] using W.smul_mem a⁻¹ hm
    exact B.cyclic W hc (fun g => hw _ _ hv)

end
end Level23.Adelic.Automorphic.Form
