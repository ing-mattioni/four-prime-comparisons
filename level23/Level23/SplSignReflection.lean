module
public import Level23.SplSignGauss

/-! The sign constituent is self-dual with global root number +1.
Normalization uses the positive real square root of the Artin conductor. -/
@[expose] public section
open Complex DirichletCharacter
namespace Level23.Artin.CubicFamily.Split
noncomputable section
variable (m : Parameter)

local instance nonzeroDiscSplReflection (m : Parameter) : NeZero (disc m).natAbs :=
  ⟨(level_pos m).ne'⟩

theorem sign_root_number : rootNumber (nebentypus (disc m)) = 1 := by
  have he : ¬ (nebentypus (disc m)).Even := DirichletCharacter.Odd.not_even _ (sign_odd m)
  have hn : (↑(Real.sqrt (level m)) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast level_pos m)).ne'
  have hc : ((disc m).natAbs : ℂ) ^ (1 / 2 : ℂ) = (↑(Real.sqrt (level m)) : ℂ) := by
    exact (Geom.normalize_level m 1).trans (cpow_one _)
  rw [rootNumber,ite_eq_right he,pow_one,sign_gauss,hc,
    mul_div_cancel_left₀ _ I_ne_zero,div_self hn]

theorem sign_reflection (s : ℂ) : signCompleted m (1-s) = signCompleted m s := by
  obtain ⟨a,he,hs⟩ := normalized_discr m
  have hn : (↑(Real.sqrt (level m)) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast level_pos m)).ne'
  have hc : ((disc m).natAbs : ℂ) ^ (s - 1 / 2 : ℂ) =
      (↑(Real.sqrt (level m)) : ℂ) ^ (2*s-1) := by
    rw [show (s - 1 / 2 : ℂ) = (2*s-1) / 2 by ring]
    exact Geom.normalize_level m _
  rw [signCompleted,signCompleted,
    (nebentypus_primitive m he hs).completedLFunction_one_sub,
    sign_root_number,(nebentypus_quadratic (negative_factor m he)).inv,hc,
    mul_one,← mul_assoc,← cpow_add _ _ hn,show 1-s+(2*s-1) = s by ring]

end
end Level23.Artin.CubicFamily.Split
