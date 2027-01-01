module
public import Level23.UnitaryGramTotal

/-! Slot maps are bounded linear when their Gram matrices are scalar multiples. -/
@[expose] public section
open UniformSpace
namespace Level23.Gram
noncomputable section

theorem Kernel.inner_generator {ι : Type} (P : Kernel ι) (i j : ι) :
    inner ℂ (P.generator i) (P.generator j) = P.K i j := by
  rw [Kernel.generator,Kernel.generator,Completion.inner_coe]
  change pairing P.K (Finsupp.single i 1) (Finsupp.single j 1) = _
  simp [pairing]

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def slot (f : E → H) (c : ℂ) (h : ∀ x y, inner ℂ (f x) (f y) = c * inner ℂ x y) :
    E →L[ℂ] H := by
  let L : E →ₗ[ℂ] H := {
    toFun := f
    map_add' x y := by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      have he (z : E) : inner ℂ (f z) (f (x+y) - (f x + f y)) = 0 := by
        rw [inner_sub_right,inner_add_right,h,h,h,inner_add_right,mul_add,sub_self]
      rw [inner_sub_left,inner_add_left,he,he,he,add_zero,sub_zero]
    map_smul' a x := by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      change inner ℂ (f (a • x) - a • f x) (f (a • x) - a • f x) = 0
      have he (z : E) : inner ℂ (f z) (f (a • x) - a • f x) = 0 := by
        rw [inner_sub_right,inner_smul_right,h,h,inner_smul_right,mul_left_comm,sub_self]
      rw [inner_sub_left,inner_smul_left,he,he,mul_zero,sub_zero] }
  refine L.mkContinuous (Real.sqrt ‖c‖) fun x => ?_
  have he := congrArg norm (h x x)
  simp only [inner_self_eq_norm_sq_to_K,norm_mul,norm_pow,RCLike.norm_ofReal,abs_norm] at he
  change ‖f x‖ ≤ _
  rw [← Real.sqrt_sq (norm_nonneg (f x)),he,Real.sqrt_mul (norm_nonneg c),
    Real.sqrt_sq (norm_nonneg x)]

end
end Level23.Gram
