module
public import Level23.SplSignBoundary
public import Level23.SplZetaClass

/-! The sign constituent at zero and both endpoints of its completion. -/
@[expose] public section
open NumberField Complex
namespace Level23.Artin.CubicFamily.Split
noncomputable section

theorem quadratic_endpoints (m : Parameter) :
    signL m 0 = (classNumber (E m) : ℂ) ∧
    signCompleted m 0 = (classNumber (E m) : ℂ) ∧
    signCompleted m 1 = (classNumber (E m) : ℂ) := by
  obtain ⟨ha,hb,hc⟩ := sign_endpoints m
  have he : signCompleted m 1 = (classNumber (E m) : ℂ) := by
    have hn : (↑(Real.sqrt (level m)) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast level_pos m)).ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hc,quadratic_value_one,ofReal_div,ofReal_mul,ofReal_natCast]
    field_simp
  exact ⟨ha.trans (hb.trans he),hb.trans he,he⟩

end
end Level23.Artin.CubicFamily.Split
