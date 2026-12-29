module
public import Level23.DedekindZeta
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-! The vertical restriction of the level-23 eta product, with the
Fricke involution centred at t = 1. Only positive t enter the integrals. -/

@[expose] public section

namespace Level23
noncomputable section

/-- At t > 0, this is F(it/√23) for F(z) = η(z)η(23z). -/
def profile (t : ℝ) : ℂ :=
  ModularForm.eta (Complex.I * ↑(t / Real.sqrt 23)) *
    ModularForm.eta (23 * (Complex.I * ↑(t / Real.sqrt 23)))

end
end Level23
