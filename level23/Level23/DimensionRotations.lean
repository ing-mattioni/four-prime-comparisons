module
public import Level23.AdelicEigen
public import Level23.DimensionAdelicOne

/-! A holomorphic function invariant under the real rotations around i
is constant. We use an orbit accumulating at 2i and the identity theorem. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold
namespace Level23.Adelic.Arch
noncomputable section

def rot (t : ℝ) : G ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero
  !![1,t;-t,1] (by simp [Matrix.det_fin_two]; nlinarith [sq_nonneg t])

theorem rot_det (t : ℝ) : (rot t).det.val = 1+t^2 := by
  simp [rot,Matrix.det_fin_two,sq]

theorem rot_pos (t : ℝ) : 0 < (rot t).det.val := by rw [rot_det]; positivity

theorem rot_denom (t : ℝ) (z : ℂ) : denom (rot t) z = 1 - t*z := by
  simp [rot,denom,sub_eq_neg_add]

theorem rot_action (t : ℝ) (z : ℍ) :
    (↑(rot t • z : ℍ) : ℂ) = ((z : ℂ) + t) / (1 - t * (z : ℂ)) := by
  rw [coe_smul_of_det_pos (rot_pos _),rot_denom]
  simp [num,rot]

theorem rot_I (t : ℝ) : rot t • I = I := by
  ext1
  rw [rot_action,coe_I,div_eq_iff]
  · linear_combination (t : ℂ) * Complex.I_sq
  · rw [← rot_denom]
    exact denom_ne_zero _ I

theorem refl_rot (t : ℝ) : J * rot t = rot (-t) * J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot,Matrix.mul_apply,Fin.sum_univ_two]

private def τ : ℍ := ⟨2 * Complex.I,by norm_num⟩

private theorem rot_ne {t : ℝ} (ht : t ≠ 0) : rot t • τ ≠ τ := by
  intro he
  have H := congrArg (fun z : ℍ => (z : ℂ)) he
  rw [rot_action,div_eq_iff (by rw [← rot_denom]; exact denom_ne_zero _ _)] at H
  change 2 * Complex.I + t = 2 * Complex.I * (1 - t * (2 * Complex.I)) at H
  apply ht
  have : (t : ℂ) = 0 := by
    linear_combination -H / 3 + (4 * (t : ℂ) / 3) * Complex.I_sq
  exact_mod_cast this

private theorem accumulating : Tendsto (fun t : ℝ => rot t • τ) (𝓝[≠] 0) (𝓝[≠] τ) := by
  have hc : ContinuousAt (fun t : ℝ => rot t • τ) 0 := by
    rw [ContinuousAt,nhds_induced,tendsto_comap_iff]
    simp only [Function.comp_def,rot_action]
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simp
  have h0 : rot 0 • τ = τ := by ext1; rw [rot_action]; simp
  rw [ContinuousAt,h0] at hc
  exact tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun _ h => rot_ne h⟩

theorem rotation_constant {h : ℍ → ℂ} (hh : MDiff h)
    (hi : ∀ t z, h (rot t • z) = h z) (z : ℍ) : h z = h I := by
  have he : (fun x : ℍ => h x - h τ) = 0 := by
    apply UpperHalfPlane.eq_zero_of_frequently (hh.sub mdifferentiable_const) (τ := τ)
    exact accumulating.frequently (Frequently.of_forall fun t => sub_eq_zero.mpr (hi t τ))
  have H (w : ℍ) := sub_eq_zero.mp (show h w - h τ = 0 from congrFun he w)
  exact (H z).trans (H I).symm

end
end Level23.Adelic.Arch
