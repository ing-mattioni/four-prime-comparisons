module
public import Level23.DimensionRotations

/-! Reconstruction and uniqueness of holomorphic matrix coefficients with
left and right rotation type, including the reflected component. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold
namespace Level23.Adelic.Arch
noncomputable section

def normalized (E : G ℝ → ℂ) (z : ℍ) := E (z.toSL2R : G ℝ) / (Real.sqrt z.im : ℂ)

theorem weight_z (z : ℍ) : weight (z.toSL2R : G ℝ) = Real.sqrt z.im := by
  have hd : denom (z.toSL2R : G ℝ) I = 1 / Real.sqrt z.im := by simp [denom]
  rw [weight,hd,Matrix.SpecialLinearGroup.coeToGL_det]
  simp

theorem reconstruct (E : G ℝ → ℂ)
    (hr : ∀ (g k : G ℝ), 0 < k.det.val → k • I = I → E (g * k) = weight k * E g)
    (g : G ℝ) (hg : 0 < g.det.val) :
    E g = weight g * normalized E (g • I) := by
  let z := g • I
  let a := (z.toSL2R : G ℝ)
  let k := a⁻¹ * g
  have ha : a.det = 1 := Matrix.SpecialLinearGroup.coeToGL_det _
  have hz : a • I = z := z.toSL2R_smul_I
  have hk : k • I = I := by
    unfold k
    rw [mul_smul]
    exact inv_smul_eq_iff.mpr hz.symm
  have hd : 0 < k.det.val := by simpa only [k,map_mul,map_inv,ha,inv_one,one_mul] using hg
  have he : a*k = g := by simp [k]
  have hw : weight g = (Real.sqrt z.im : ℂ) * weight k := by
    conv_lhs => rw [← he]
    rw [← weight_z]
    change weight (a * k) = weight a * weight k
    rw [weight,weight,weight,map_mul,Units.val_mul,Real.sqrt_mul
      (show 0 ≤ a.det.val from by rw [ha]; exact zero_le_one),Complex.ofReal_mul,
      denom_cocycle_σ,σ,ite_eq_left hd,ContinuousAlgEquiv.refl_apply,hk]
    ring
  change E g = weight g * (E a / (Real.sqrt z.im : ℂ))
  rw [hw,← he,hr _ _ hd hk]
  have hs : (Real.sqrt z.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr z.im_pos).ne'
  field_simp

theorem weighted_rot (s : ℂ) (hs : s^2 = -1) (t : ℝ) (z : ℍ) :
    (↑(rot t • z : ℍ) : ℂ) + s = ((z : ℂ) + s) * (1 - t*s) / (1 - t*(z : ℂ)) := by
  have hd : 1 - t*(z : ℂ) ≠ 0 := by rw [← rot_denom]; exact denom_ne_zero _ _
  rw [rot_action,eq_div_iff hd,add_mul,div_mul_cancel₀ _ hd]
  linear_combination (t : ℂ) * hs

theorem reconstruct_rot (E : G ℝ → ℂ)
    (hr : ∀ (g k : G ℝ), 0 < k.det.val → k • I = I → E (g * k) = weight k * E g)
    (s : ℂ) (hs : s^2 = -1)
    (hl : ∀ (t : ℝ) (g : G ℝ),
      E (rot t * g) = (Real.sqrt (rot t).det.val : ℂ) / (1 - t*s) * E g)
    (t : ℝ) (z : ℍ) :
    ((↑(rot t • z : ℍ) : ℂ) + s) * normalized E (rot t • z) =
      ((z : ℂ) + s) * normalized E z := by
  let g := (z.toSL2R : G ℝ)
  have hz : g • I = z := z.toSL2R_smul_I
  have hd : g.det = 1 := Matrix.SpecialLinearGroup.coeToGL_det _
  have hp := rot_pos t
  have H := hl t g
  rw [reconstruct E hr (rot t * g) (by rwa [map_mul,hd,mul_one]),
    reconstruct E hr g (by rw [hd]; exact one_pos),mul_smul,hz] at H
  have hw : weight (rot t * g) =
      (Real.sqrt (rot t).det.val : ℂ) / (1 - t*(z : ℂ)) * weight g := by
    have hg : 0 < g.det.val := by rw [hd]; exact one_pos
    rw [weight,weight,map_mul,Units.val_mul,Real.sqrt_mul hp.le,Complex.ofReal_mul,
      denom_cocycle_σ,σ,ite_eq_left hg,ContinuousAlgEquiv.refl_apply,hz,rot_denom,div_mul_div_comm]
  have hn : 1 - t*s ≠ 0 := by
    intro he
    have Hs := congrArg (fun x : ℂ => x^2) (sub_eq_zero.mp he)
    simp only [one_pow,mul_pow,hs,mul_neg_one] at Hs
    have Hr : (1:ℝ) = -(t^2) := by exact_mod_cast Hs
    nlinarith [sq_nonneg t]
  have hD : 1 - t*(z : ℂ) ≠ 0 := by rw [← rot_denom]; exact denom_ne_zero _ _
  have hW : weight g ≠ 0 := by
    rw [show weight g = _ from weight_z z]
    exact_mod_cast (Real.sqrt_pos.mpr z.im_pos).ne'
  have hS : (Real.sqrt (rot t).det.val : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  rw [hw] at H
  rw [weighted_rot s hs]
  field_simp at H ⊢
  linear_combination ((z : ℂ) + s) * H

theorem reconstruct_zero (E : G ℝ → ℂ)
    (hh : MDiff (normalized E))
    (hr : ∀ (g k : G ℝ), 0 < k.det.val → k • I = I → E (g * k) = weight k * E g)
    (s : ℂ) (hs : s^2 = -1)
    (hl : ∀ (t : ℝ) (g : G ℝ),
      E (rot t * g) = (Real.sqrt (rot t).det.val : ℂ) / (1 - t*s) * E g)
    (he : (Complex.I+s)*E 1 = 0)
    (g : G ℝ) (hg : 0 < g.det.val) : E g = 0 := by
  let a := fun z : ℍ => (z : ℂ) + s
  have ha : MDiff a := mdifferentiable_coe.add mdifferentiable_const
  have hb : a * normalized E = 0 := by
    funext z
    have H := rotation_constant (ha.mul hh) (reconstruct_rot E hr s hs hl) z
    rw [Pi.mul_apply,Pi.mul_apply] at H
    have h1 := reconstruct E hr 1 (by simp)
    rw [one_smul,show weight (1 : G ℝ) = 1 by simp [weight,denom],one_mul] at h1
    rw [Pi.mul_apply,H,← h1]
    exact he
  have hne : a ≠ 0 := by
    intro hz
    have H := congrFun hz (⟨2 * Complex.I, by norm_num⟩ : ℍ)
    change 2 * Complex.I + s = 0 at H
    rw [show s = -(2 * Complex.I) by linear_combination H,neg_sq,mul_pow,Complex.I_sq] at hs
    norm_num at hs
  rw [reconstruct E hr g hg, ((UpperHalfPlane.mul_eq_zero_iff ha hh).mp hb).resolve_left hne,
    Pi.zero_apply,mul_zero]

end
end Level23.Adelic.Arch
