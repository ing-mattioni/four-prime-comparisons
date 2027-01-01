module
public import Level23.DimensionAdelic

/-! Holomorphic dependence of every translate along the real section. -/
@[expose] public section
open UpperHalfPlane OMA.P_mo_398280_R1_H4
open scoped MatrixGroups ModularForm Manifold
namespace Level23.Adelic
noncomputable section

theorem point_translate (x : G A) {q : G ℚ} (hq : Good x q) (z : ℍ) :
    lift (x * point z) / (Real.sqrt z.im : ℂ) =
    (Real.sqrt (qReal q * arch x).det.val : ℂ) * fFun ((qReal q * arch x) • z) /
      denom (qReal q * arch x) z := by
  let g := qReal q * arch x
  let k := (z.toSL2R : G ℝ)
  have he : k.det = 1 := Matrix.SpecialLinearGroup.coeToGL_det _
  have hs : k • I = z := z.toSL2R_smul_I
  have hd : denom k I = 1 / Real.sqrt z.im := by simp [k,denom]
  have hp : Good (x * point z) q := by
    refine ⟨by simpa only [point,map_mul,finite_join,mul_one] using hq.1,?_⟩
    rw [point,map_mul arch,arch_join,← mul_assoc,map_mul,he,mul_one]
    exact hq.2
  rw [lift_eq hp,point,map_mul arch,arch_join,← mul_assoc,realValue,map_mul,he,mul_one,
    mul_smul,hs,denom_cocycle_σ,σ,ite_eq_left (show 0 < k.det.val by simp [he]),ContinuousAlgEquiv.refl_apply,hd,hs]
  have hn : (Real.sqrt z.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr z.im_pos).ne'
  have := denom_ne_zero g z
  field_simp

theorem point_holomorphic (x : G A) :
    MDiff (fun z : ℍ => lift (x * point z) / (Real.sqrt z.im : ℂ)) := by
  obtain ⟨q,hq⟩ := decomposition x
  simp_rw [point_translate x hq,div_eq_mul_inv,← zpow_neg_one]
  have hf : MDiff fFun := Classical.cusp.holo'
  exact .mul (.mul mdifferentiable_const (hf.comp (mdifferentiable_smul hq.2)))
    (mdifferentiable_denom_zpow _ _)

end
end Level23.Adelic
