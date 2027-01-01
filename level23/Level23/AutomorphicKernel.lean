module
public import Level23.AdelicStrong

/-!
Every normal subgroup containing an identity neighbourhood in GL₂(𝔸_f)
contains SL₂(𝔸_f). Conjugation scales each elementary matrix by a factorial
tending to zero. The elimination step adapts the simultaneous pivot of
AdelicStrong to an arbitrary subgroup.
-/
@[expose] public section

open Topology Filter
namespace Level23.Adelic.Automorphic
noncomputable section

theorem factorial_limit :
    Tendsto (fun n : ℕ => (n.factorial : F)) atTop (𝓝 0) := by
  refine tendsto_integral (fun n => natCast_mem _ _) ?_
  intro v
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [map_natCast]
  exact factorial_small v

variable (S : Subgroup (G F)) [S.Normal] (ho : (S : Set (G F)) ∈ 𝓝 (1 : G F))
include ho

theorem upper_normal (x : F) : upper x ∈ S := by
  have ht := (upper_cont.tendsto 0).comp
    (show Tendsto (fun n : ℕ => (n.factorial : F) * x) atTop (𝓝 0) by
      simpa using factorial_limit.mul_const x)
  rw [show upper (0 : F) = 1 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upper]] at ht
  obtain ⟨n,hn⟩ := (ht.eventually ho).exists
  let u := Units.map qf.toMonoidHom (Units.mk0 (n.factorial : ℚ) (by positivity))
  have hu : u.val = (n.factorial : F) := map_natCast qf _
  have eq : scale u 1 * upper x * (scale u 1)⁻¹ = upper ((n.factorial : F) * x) := by
    rw [← hu]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scale,upper,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
  change upper ((n.factorial : F) * x) ∈ S at hn
  rw [← eq] at hn
  have h := (inferInstance : S.Normal).mem_comm_iff.mp hn
  simpa only [inv_mul_cancel_left] using h

theorem lower_normal (x : F) : lower x ∈ S := by
  have ht := (lower_cont.tendsto 0).comp
    (show Tendsto (fun n : ℕ => (n.factorial : F) * x) atTop (𝓝 0) by
      simpa using factorial_limit.mul_const x)
  rw [show lower (0 : F) = 1 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lower]] at ht
  obtain ⟨n,hn⟩ := (ht.eventually ho).exists
  let u := Units.map qf.toMonoidHom (Units.mk0 (n.factorial : ℚ) (by positivity))
  have hu : u.val = (n.factorial : F) := map_natCast qf _
  have eq : scale 1 u * lower x * (scale 1 u)⁻¹ = lower ((n.factorial : F) * x) := by
    rw [← hu]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scale,lower,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
  change lower ((n.factorial : F) * x) ∈ S at hn
  rw [← eq] at hn
  have h := (inferInstance : S.Normal).mem_comm_iff.mp hn
  simpa only [inv_mul_cancel_left] using h

theorem scale_normal (u : Fˣ) : scale u u⁻¹ ∈ S := by
  have he : scale u u⁻¹ = upper u.val * lower (-u.inv) * upper u.val *
      (upper (-1) * lower 1 * upper (-1)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper,lower,scale,Matrix.mul_apply,Fin.sum_univ_two]
  rw [he]
  exact S.mul_mem
    (S.mul_mem (S.mul_mem (upper_normal S ho _) (lower_normal S ho _)) (upper_normal S ho _))
    (S.mul_mem (S.mul_mem (upper_normal S ho _) (lower_normal S ho _)) (upper_normal S ho _))

theorem diagonalize_normal (g : G F) (hg : g.det = 1) (ha : IsUnit (g 0 0)) : g ∈ S := by
  obtain ⟨u,hu⟩ := ha
  have hd := congrArg Units.val hg
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,← hu,Units.val_one] at hd
  have he : g 1 1 = g 1 0 * u.inv * g 0 1 + u.inv := by
    apply u.isUnit.mul_left_cancel
    rw [mul_add]
    rw [show u.val * (g 1 0 * u.inv * g 0 1) = u.val * u.inv * (g 0 1 * g 1 0) by ring]
    rw [u.val_inv,one_mul]
    linear_combination hd
  have h : g = lower (g 1 0 * u.inv) * scale u u⁻¹ * upper (u.inv * g 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper, lower, scale, Matrix.mul_apply, Fin.sum_univ_two, ← hu,
        mul_assoc, he]
  exact h.symm ▸ S.mul_mem (S.mul_mem (lower_normal S ho _) (scale_normal S ho _)) (upper_normal S ho _)


theorem det_one_normal (g : G F) (hg : g.det = 1) : g ∈ S := by
  let t := selector (g 0 0) (g 1 0)
  have he : (g⁻¹) 0 0 * g 0 0 + (g⁻¹) 0 1 * g 1 0 = 1 := by
    have H := congrArg (fun m : G F => m 0 0) (inv_mul_cancel g)
    simpa only [Units.val_mul,Units.val_one,Matrix.one_apply_eq,Matrix.mul_apply,Fin.sum_univ_two] using H
  have hu : IsUnit ((upper t * g) 0 0) := by
    rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]
    change IsUnit (1 * g 0 0 + t * g 1 0)
    rw [one_mul]
    exact pivot_unit _ _ _ _ he
  exact (S.mul_mem_cancel_left (upper_normal S ho t)).mp
    (diagonalize_normal S ho _ (by rw [map_mul,det_upper,hg,one_mul]) hu)

end
end Level23.Adelic.Automorphic
