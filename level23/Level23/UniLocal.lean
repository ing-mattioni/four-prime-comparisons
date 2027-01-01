module
public import Level23.PSAllPrimes

/-! Local input for the squarefree-level weight-one representation. -/
@[expose] public section
open NumberField IsDedekindDomain
namespace Level23.Adelic.Uniform
noncomputable section

class Spec (v : Place) where
  bad : Prop
  a : ℂ
  ω : (localRing v)ˣ →* ℂ
  ω_norm : ∀ t, ‖ω t‖ = 1
  ω_sq : ∀ t, ω t ^ 2 = 1
  ω_good : ¬bad → ∀ t : (localRing v)ˣ, ‖t.val‖ = 1 → ω t = 1
  ω_small : ∀ t : (localRing v)ˣ, ‖t.val - 1‖ < 1 → ω t = 1
  ω_bad : bad → ∃ t : (localRing v)ˣ, ‖t.val‖ = 1 ∧ ω t = -1
  a_bad : bad → a = 1

variable (v : Place) [Spec v]
abbrev bad := Spec.bad (v := v)
abbrev eigen := Spec.a (v := v)
abbrev centre := Spec.ω (v := v)

end
end Level23.Adelic.Uniform
