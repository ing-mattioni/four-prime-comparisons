module
public import Level23.HardyCoefficient

/-! Rotational covariance of the two Szegő summands. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold InnerProductSpace ComplexConjugate
namespace Level23.Adelic.Automorphic
open Form Arch
noncomputable section

def rotationSpace (χ : ℝ → ℂ) : Submodule ℂ Hardy where
  carrier := {f | ∀ t, infinityAction (rot t) f = χ t • f}
  zero_mem' := by intro t; simp
  add_mem' := by
    intro f g hf hg t
    rw [map_add,hf,hg,smul_add]
  smul_mem' := by
    intro c f hf t
    rw [map_smul,hf,smul_comm]

variable {χ : ℝ → ℂ}

theorem reflected_rot (t : ℝ) : J * rot t * J = rot (-t) := by
  rw [refl_rot,mul_assoc,← sq,J_sq,mul_one]

theorem rot_cross (t : ℝ) (z : ℍ) :
    (↑(rot t • z : ℍ) : ℂ) * (1 - t * (z : ℂ)) = z + (t : ℂ) := by
  rw [rot_action,div_mul_cancel₀ _ (by rw [← rot_denom]; exact denom_ne_zero _ _)]

theorem rot_inverse (t : ℝ) (z : ℍ) : rot (-t) • (rot t • z) = z := by
  apply UpperHalfPlane.ext
  rw [rot_action,div_eq_iff (by rw [← rot_denom]; exact denom_ne_zero _ _),Complex.ofReal_neg]
  linear_combination rot_cross t z

theorem rotation_forward (f : rotationSpace χ) (t : ℝ) (z : ℍ) :
    (Real.sqrt (rot t).det.val : ℂ) / (1 - t * (z : ℂ)) *
      (χ t * f.val (true,rot t • z)) = f.val (true,z) := by
  have he : conj ((Real.sqrt (J * rot t * J).det.val : ℂ) /
      denom (J * rot t * J) (↑(J • z : ℍ))) =
      (Real.sqrt (rot t).det.val : ℂ) / (1 - t * (z : ℂ)) := by
    rw [reflected_rot,rot_denom,coe_J_smul,rot_det,rot_det,neg_sq,Complex.ofReal_neg,
      neg_mul_neg,map_div₀,map_sub,map_one,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
      starRingEnd_self_apply]
  have h : conj ((Real.sqrt (J * rot t * J).det.val : ℂ) /
      denom (J * rot t * J) (↑(J • z : ℍ))) *
      infinityAction (rot t) f.val (true,rot t • z) = f.val (true,z) :=
    petersson.action_right weak_holomorphic _ (rot_pos t) z f.val
  have hf : infinityAction (rot t) f.val = χ t • f.val := f.property t
  rwa [he,hf,← Sz_inner (true,rot t • z),inner_smul_right,Sz_inner] at h

theorem rotation_backward (f : rotationSpace χ) (t : ℝ) (z : ℍ) :
    (Real.sqrt (rot t).det.val : ℂ) / (1 + t * (↑(rot t • z : ℍ) : ℂ)) *
      (χ t * f.val (false,z)) = f.val (false,rot t • z) := by
  let u := rot t • z
  have he : conj ((Real.sqrt (rot t).det.val : ℂ) / denom (rot t) (↑(J • u : ℍ))) =
      (Real.sqrt (rot t).det.val : ℂ) / (1 + t * (u : ℂ)) := by
    rw [rot_denom,coe_J_smul,mul_neg,sub_neg_eq_add,map_div₀,map_add,map_one,map_mul,
      Complex.conj_ofReal,Complex.conj_ofReal,starRingEnd_self_apply]
  have h : conj ((Real.sqrt (rot t).det.val : ℂ) / denom (rot t) (↑(J • u : ℍ))) *
      infinityAction (rot t) f.val (false,(J * rot t * J) • u) = f.val (false,u) :=
    petersson.action_left weak_holomorphic _ (rot_pos t) u f.val
  have hf : infinityAction (rot t) f.val = χ t • f.val := f.property t
  have hu : (J * rot t * J) • u = z := by rw [reflected_rot]; exact rot_inverse t z
  rwa [he,hu,hf,← Sz_inner (false,z),inner_smul_right,Sz_inner] at h

theorem rotation_multiplier (t : ℝ) (z : ℍ) (s : ℂ) :
    ((↑(rot t • z : ℍ) : ℂ)^2+1) * (s / (1 + t * (↑(rot t • z : ℍ) : ℂ))) =
      ((z : ℂ)^2+1) * (s / (1 - t * (z : ℂ))) := by
  have hd : 1 - t * (z : ℂ) ≠ 0 := by rw [← rot_denom]; exact denom_ne_zero _ _
  have hu : 1 + t * (↑(rot t • z : ℍ) : ℂ) ≠ 0 := by
    rw [← sub_neg_eq_add,← neg_mul,← Complex.ofReal_neg,← rot_denom]
    exact denom_ne_zero _ _
  rw [← mul_div_assoc,← mul_div_assoc,div_eq_div_iff hu hd]
  linear_combination s * ((↑(rot t • z : ℍ) : ℂ) + z) * rot_cross t z

theorem rotation_cross (f g : rotationSpace χ) (t : ℝ) (z : ℍ) :
    ((↑(rot t • z : ℍ) : ℂ)^2+1) * f.val (false,rot t • z) * g.val (true,rot t • z) =
      ((z : ℂ)^2+1) * f.val (false,z) * g.val (true,z) := by
  rw [← rotation_backward f,← rotation_forward g t z,← mul_assoc,rotation_multiplier]
  ring

end
end Level23.Adelic.Automorphic
