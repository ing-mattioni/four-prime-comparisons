module
public import Level23.HardyCorrespondence

/-! The two extremal types have multiplicity one at infinity. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold InnerProductSpace ComplexConjugate
namespace Level23.Adelic.Automorphic
open Form Arch
noncomputable section

theorem hardy_level (f : Hardy) (k : K1) :
    petersson.π (inc k) (hardyEmbedding f) = hardyEmbedding f := by
  have hc : ∀ s ∈ realInc.range, Commute s (inc k) := by
    rintro _ ⟨g,rfl⟩
    exact inc_commutes g k
  have hm := hardyEmbedding_mem f
  rw [realCyclic_eq_local] at hm
  have h := petersson.centralizer_scalar realInc.range (inc k) hc 1
    (by rw [one_smul,vector_level]) _ hm
  rwa [one_smul] at h

theorem weight_line (f : Hardy) :
    (∀ k : G ℝ, 0 < k.det.val → k • I = I → infinityAction k f = weight k • f) ↔
      ∃ c : ℂ, f = c • Sz (false,I) := by
  constructor
  · intro h
    have hu (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
        petersson.archRep k (hardyEmbedding f) = weight k • hardyEmbedding f := by
      rw [← hardyEmbedding_intertwines,h k hp hk,map_smul]
    obtain ⟨c,hc⟩ := unique_type _ (hardy_level f) hu
    refine ⟨c * (‖petersson.vector‖ : ℂ),hardyEmbedding.injective ?_⟩
    have hn : (‖petersson.vector‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr petersson.vector_ne_zero
    rw [map_smul,hardyEmbedding_pure,hc,Form.pure,smul_smul,mul_assoc,mul_inv_cancel₀ hn,mul_one]
  · rintro ⟨c,rfl⟩ k hp hk
    rw [map_smul,extremal_weight k hp hk,smul_comm]

theorem reflected_line (f : Hardy) :
    (∀ k : G ℝ, 0 < k.det.val → k • I = I → infinityAction k f = conj (weight k) • f) ↔
      ∃ c : ℂ, f = c • Sz (true,I) := by
  constructor
  · intro h
    have hmul (a b : G ℝ) (v : Hardy) :
        infinityAction (a*b) v = infinityAction a (infinityAction b v) := by
      rw [map_mul]; rfl
    have he : J • I = I := by apply UpperHalfPlane.ext; simp [coe_J_smul]
    have hu (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
        infinityAction k (infinityAction J f) = weight k • infinityAction J f := by
      have hs : (J*k*J) • I = I := by rw [mul_smul,mul_smul,he,hk,he]
      have he' : k * J = J * (J*k*J) := by rw [← mul_assoc,← mul_assoc,← sq,J_sq,one_mul]
      rw [← hmul,he',hmul,h _ (conjugate_positive _ hp) hs,reflected_weight,
        starRingEnd_self_apply,map_smul]
    obtain ⟨c,hc⟩ := (weight_line _).mp hu
    have hJ : infinityAction J (Sz (false,I)) = Sz (true,I) :=
      petersson.action_Sz_J weak_holomorphic false I
    have H := congrArg (infinityAction J) hc
    rw [← hmul,← sq,J_sq,map_one,map_smul,hJ] at H
    exact ⟨c,H⟩
  · rintro ⟨c,rfl⟩ k hp hk
    rw [map_smul,extremal_reflected k hp hk,smul_comm]

theorem extremal_nonzero (b : Bool) : Sz (b,I) ≠ 0 := by
  intro h
  have he : hardyEmbedding (Sz (false,I)) ≠ 0 := by
    rw [hardyEmbedding_pure]
    intro he
    have hn := petersson.norm_pure
    rw [he,norm_zero] at hn
    exact zero_ne_one hn
  apply he
  cases b
  · rw [h,map_zero]
  · have hJ : infinityAction J (Sz (true,I)) = Sz (false,I) :=
      petersson.action_Sz_J weak_holomorphic true I
    rw [← hJ,h,map_zero,map_zero]

end
end Level23.Adelic.Automorphic
