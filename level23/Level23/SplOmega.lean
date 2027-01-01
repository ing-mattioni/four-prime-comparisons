module
public import Level23.SplAnalytic
public import Level23.SplCharacter
public import Level23.SplSign

/-! Identification of the odd character of GL₁ with the sign motive. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open Adelic Reciprocity
variable {m : Parameter} (h : System m)

theorem omega_factors : h.datum.omegaFactors = signFactors m := by
  refine congrArg₂ Factors.mk (funext fun p => ?_) (funext fun s => ?_)
  · exact h.datum.omega_polynomial p
  have he : atReal h.datum.ω (-1) = -1 := h.datum.props.sign
  simp only [Uniform.Datum.heckeConductor_eq,he,ite_true]
  rfl

theorem omega_continues :
    h.datum.omegaFactors.Continues (signL m) (signCompleted m) := by
  rw [omega_factors h]
  exact sign_continues m

theorem omega_values (v : h.datum.omegaFactors.Valid) :
    h.datum.omegaFactors.ordinary v = signL m ∧
    h.datum.omegaFactors.completed v = signCompleted m := by
  have he := h.datum.omegaFactors.values v (omega_continues h)
  rw [normal_entire (sign_entire m).1,normal_entire (sign_entire m).2] at he
  exact he

end
end Level23.Artin.CubicFamily.Split
