module
public import Level23.HardyRotation

/-! All real rotation characters have multiplicity at most one. Two
evaluations suffice by holomorphic uniqueness, and their product
vanishes on each common eigenspace by the rotation identity. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold InnerProductSpace ComplexConjugate
namespace Level23.Adelic.Automorphic
open Form Arch
noncomputable section

private def p : ℍ := ⟨1 + Complex.I,by norm_num⟩

private theorem p_moved {t : ℝ} (ht : t ≠ 0) : rot t • p ≠ p := by
  intro he
  have H := congrArg (fun z : ℍ => (z : ℂ)) he
  rw [rot_action,div_eq_iff (by rw [← rot_denom]; exact denom_ne_zero _ _)] at H
  have h : (t : ℂ) * (1 + (p : ℂ)^2) = 0 := by linear_combination H
  have hne : 1 + (p : ℂ)^2 ≠ 0 := by
    intro he'
    have h' := congrArg Complex.im he'
    norm_num [p,sq] at h'
  exact ht (by exact_mod_cast (mul_eq_zero.mp h).resolve_right hne)

private theorem p_accumulates : Tendsto (fun t : ℝ => rot t • p) (𝓝[≠] 0) (𝓝[≠] p) := by
  have hc : ContinuousAt (fun t : ℝ => rot t • p) 0 := by
    rw [ContinuousAt,nhds_induced,tendsto_comap_iff]
    simp only [Function.comp_def,rot_action]
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simp
  have h0 : rot 0 • p = p := by ext1; rw [rot_action]; simp
  rw [ContinuousAt,h0] at hc
  exact tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun _ h => p_moved h⟩

variable {χ : ℝ → ℂ}

private theorem rot_zero (f : rotationSpace χ) (b : Bool) (hv : f.val (b,p) = 0) :
    ∀ z, f.val (b,z) = 0 := by
  have he (t : ℝ) : f.val (b,rot t • p) = 0 := by
    cases b
    · rw [← rotation_backward,hv,mul_zero,mul_zero]
    · have h := rotation_forward f (-t) (rot t • p)
      rw [rot_inverse,hv,mul_zero,mul_zero] at h
      exact h.symm
  have h := eq_zero_of_frequently (szego_holomorphic f.val b) (τ := p)
    (p_accumulates.frequently (Frequently.of_forall he))
  exact fun z => congrFun h z

private theorem forbid_pair (f g : rotationSpace χ) :
    f.val (false,p) * g.val (true,p) = 0 := by
  let a := fun z : ℍ => (z : ℂ)^2 + 1
  have ha : MDiff a := (mdifferentiable_coe.pow 2).add mdifferentiable_const
  have H := rotation_constant ((ha.mul (szego_holomorphic f.val false)).mul
      (szego_holomorphic g.val true)) (rotation_cross f g) p
  simp only [Pi.mul_apply,a,coe_I,Complex.I_sq,neg_add_cancel,zero_mul,mul_assoc] at H
  have hne : (p : ℂ)^2 + 1 ≠ 0 := by
    intro he
    have h' := congrArg Complex.im he
    norm_num [p,sq] at h'
  exact (mul_eq_zero.mp H).resolve_left hne

private def valueAt (χ : ℝ → ℂ) (b : Bool) : rotationSpace χ →ₗ[ℂ] ℂ :=
  (RKHS.eval Hardy (b,p)).toLinearMap.comp (rotationSpace χ).subtype

private theorem valueAt_injective (b : Bool)
    (h : ∀ f : rotationSpace χ, f.val (!b,p) = 0) : Function.Injective (valueAt χ b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  change RKHS.eval Hardy (b,p) f.val = 0 at hf
  rw [RKHS.eval_apply] at hf
  have hb := rot_zero f b hf
  have hn := rot_zero f (!b) (h f)
  apply Subtype.ext
  apply RKHS.ext
  rintro ⟨c,z⟩
  change f.val (c,z) = (0 : Hardy) (c,z)
  rw [RKHS.coe_zero,Pi.zero_apply]
  cases b <;> cases c
  · exact hb z
  · exact hn z
  · exact hn z
  · exact hb z

theorem rotation_embedding (χ : ℝ → ℂ) :
    ∃ T : rotationSpace χ →ₗ[ℂ] ℂ, Function.Injective T := by
  by_cases h : ∀ f : rotationSpace χ, f.val (false,p) = 0
  · exact ⟨_,valueAt_injective true h⟩
  push Not at h
  obtain ⟨f,hf⟩ := h
  exact ⟨_,valueAt_injective false (fun g => (mul_eq_zero.mp (forbid_pair f g)).resolve_left hf)⟩

theorem rotation_admissible (χ : ℝ → ℂ) :
    FiniteDimensional ℂ (rotationSpace χ) ∧ Module.finrank ℂ (rotationSpace χ) ≤ 1 := by
  obtain ⟨T,hT⟩ := rotation_embedding χ
  exact ⟨FiniteDimensional.of_injective T hT,by simpa using LinearMap.finrank_le_finrank_of_injective hT⟩

end
end Level23.Adelic.Automorphic
