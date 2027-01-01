module
public import Level23.PlaceSpherical
public import Level23.Satake

/-! Ordered normalized induction data. The conductor-one character, if present,
is in the second coordinate. -/
@[expose] public section
open NumberField OMA.P_mo_398280_R1_H4
open scoped Classical
namespace Level23.Adelic.Principal
noncomputable section

local instance instPrimePSChar (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

structure Param (v : Place) where
  first : (localRing v)ˣ →* ℂ
  second : (localRing v)ˣ →* ℂ
  first_unit : ∀ t : (localRing v)ˣ, ‖t.val‖ = 1 → first t = 1
  second_unit : v ≠ place23 → ∀ t : (localRing v)ˣ, ‖t.val‖ = 1 → second t = 1
  second_small : ∀ t : (localRing v)ˣ, ‖t.val - 1‖ < 1 → second t = 1
  first_norm : ∀ t, ‖first t‖ = 1
  second_norm : ∀ t, ‖second t‖ = 1
  central : ∀ t, first t * second t = omegaP v (fromPadic v t)
  trace : first (uniformizer v) + (if v = place23 then 0 else second (uniformizer v)) =
    (e (prime v) : ℂ)
  first_lc : IsLocallyConstant first
  second_lc : IsLocallyConstant second

end
end Level23.Adelic.Principal
