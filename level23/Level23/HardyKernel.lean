module
public import Level23.HardyOrbit

/-! The two orthogonal Szegő kernels of the real representation. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold InnerProductSpace ComplexConjugate
namespace Level23.Adelic.Automorphic.Form
open Arch
noncomputable section

variable (B : Form)
private theorem matrix_identity (hh : B.ArchHolomorphic) (L : B.H →L[ℂ] ℂ)
    (s : ℂ) (hs : s^2 = -1)
    (hl : ∀ (t : ℝ) (u : B.H),
      L (B.archRep (rot t) u) = (Real.sqrt (rot t).det.val : ℂ) / (1 - t*s) * L u)
    (z : ℍ) : ((z : ℂ) + s) * L (B.wave z) = (Complex.I+s) * L B.pure := by
  let E := fun g : G ℝ => L (B.archRep g B.pure)
  have hr (a k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
      E (a*k) = weight k * E a := by
    unfold E
    rw [rep_mul,pure_rot _ _ hp hk,map_smul,map_smul,smul_eq_mul]
  have hL (t : ℝ) (g : G ℝ) : E (rot t*g) =
      (Real.sqrt (rot t).det.val : ℂ) / (1 - t*s) * E g := by
    unfold E
    rw [rep_mul,hl]
  let a := fun z : ℍ => (z : ℂ) + s
  have ha : MDiff a := mdifferentiable_coe.add mdifferentiable_const
  have he : normalized E = fun z : ℍ => L (B.wave z) := by
    funext w
    rw [normalized,wave,map_smul,smul_eq_mul,div_eq_inv_mul]
  have hN : MDiff (normalized E) := he.symm ▸ B.wave_holomorphic hh L
  have H := rotation_constant (ha.mul hN) (reconstruct_rot E hr s hs hL) z
  rw [Pi.mul_apply,Pi.mul_apply,he] at H
  simpa only [a,coe_I,B.wave_I] using H

theorem scalar_wave (hh : B.ArchHolomorphic) (z : ℍ) :
    ⟪B.pure,B.wave z⟫_ℂ = 2 * Complex.I / ((z : ℂ) + Complex.I) := by
  have H := B.matrix_identity hh (innerSL ℂ B.pure) Complex.I Complex.I_sq (by
    intro t u
    rw [innerSL_apply_apply,innerSL_apply_apply,pure_dual _ _ (rot_pos _) (rot_I _),
      weight,rot_denom,coe_I]) z
  have h : (z : ℂ) + Complex.I ≠ 0 := by
    intro hz
    have him := congrArg Complex.im hz
    rw [Complex.add_im,Complex.I_im,Complex.zero_im] at him
    change z.im + 1 = 0 at him
    linarith [z.im_pos]
  rw [eq_div_iff h,mul_comm]
  simpa [innerSL_apply_apply,inner_self_eq_norm_sq_to_K,norm_pure,two_mul] using H

theorem scalar_reflected (hh : B.ArchHolomorphic) (z : ℍ) :
    ⟪B.pure,B.archRep J (B.wave z)⟫_ℂ = 0 := by
  let L := (innerSL ℂ B.pure).comp
    (B.archRep J).toContinuousLinearEquiv.toContinuousLinearMap
  have he (v : B.H) : L v = ⟪B.pure,B.archRep J v⟫_ℂ := rfl
  have H := B.matrix_identity hh L (-Complex.I) (by rw [neg_sq,Complex.I_sq]) (by
    intro t u
    rw [he,he,← rep_mul,refl_rot,rep_mul,pure_dual _ _ (rot_pos _) (rot_I _),
      weight,rot_denom,coe_I,rot_det,rot_det,neg_sq,Complex.ofReal_neg,neg_mul,mul_neg])
  let a := fun z : ℍ => (z : ℂ) + -Complex.I
  have ha : MDiff a := mdifferentiable_coe.add mdifferentiable_const
  have hz : a * (fun w : ℍ => L (B.wave w)) = 0 := by
    funext w
    exact (H w).trans (by rw [add_neg_cancel,zero_mul]; rfl)
  have hn : a ≠ 0 := by
    intro h
    have H := congrFun h (⟨2 * Complex.I, by norm_num⟩ : ℍ)
    change 2 * Complex.I + -Complex.I = 0 at H
    exact Complex.I_ne_zero (by linear_combination H)
  exact congrFun (((UpperHalfPlane.mul_eq_zero_iff ha (B.wave_holomorphic hh L)).mp hz).resolve_left hn) z

theorem wave_translate (z w : ℍ) :
    B.archRep (z.toSL2R : G ℝ) (B.wave w) =
      (Real.sqrt z.im : ℂ) • B.wave ((z.toSL2R : G ℝ) • w) := by
  rw [wave_covariant _ _ (by rw [Matrix.SpecialLinearGroup.coeToGL_det]; exact one_pos)]
  simp [denom]

theorem wave_affine (z w : ℍ) :
    (↑((z.toSL2R : G ℝ) • w : ℍ) : ℂ) - conj (z : ℂ) =
      z.im * ((w : ℂ) + Complex.I) := by
  have hs : (Real.sqrt z.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr z.im_pos).ne'
  have he : (Real.sqrt z.im : ℂ)^2 = z.im := by exact_mod_cast Real.sq_sqrt z.im_pos.le
  have h : conj (z : ℂ) = z.re - z.im * Complex.I := by
    rw [← Complex.re_add_im (z : ℂ),map_add,map_mul,Complex.conj_I,
        Complex.conj_ofReal,Complex.conj_ofReal,mul_neg,sub_eq_add_neg]
    rfl
  rw [coe_smul_of_det_pos (by rw [Matrix.SpecialLinearGroup.coeToGL_det]; exact one_pos),h]
  simp [num,denom]
  field_simp
  linear_combination (w : ℂ) * he

theorem wave_gram (hh : B.ArchHolomorphic) (z w : ℍ) :
    ⟪B.wave z,B.wave w⟫_ℂ = 2 * Complex.I / ((w : ℂ) - conj (z : ℂ)) := by
  let a := (z.toSL2R : G ℝ)
  obtain ⟨u,rfl⟩ : ∃ u : ℍ, w = a • u := ⟨a⁻¹ • w,(smul_inv_smul _ _).symm⟩
  have H := (B.archRep a).inner_map_map B.pure (B.wave u)
  have he : B.archRep a B.pure = (Real.sqrt z.im : ℂ) • B.wave z := by
    have H := B.wave_translate z I
    rw [B.wave_I,show (z.toSL2R : G ℝ) • I = z from z.toSL2R_smul_I] at H
    exact H
  rw [he,wave_translate,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,← sq,
    ← Complex.ofReal_pow,Real.sq_sqrt z.im_pos.le,scalar_wave _ hh] at H
  rw [wave_affine, mul_comm (z.im : ℂ),← div_div,eq_div_iff (by exact_mod_cast z.im_pos.ne')]
  rw [mul_comm]
  exact H

end
end Level23.Adelic.Automorphic.Form
