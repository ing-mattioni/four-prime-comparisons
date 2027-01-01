module
public import Level23.PSSection
public import Level23.PSCharBuild

/-! The local level fixes a single line in normalized induction. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSFixed (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

namespace Param
variable (P : Param v)

theorem weyl_zero (Q : Param place23) (f : Mat place23 → ℂ) (hm : f ∈ Q.smooth)
    (hk : ∀ g k, k ∈ levelP place23 → f (g*k) = f g) : f (weylP place23) = 0 := by
  let t := (-1 : (localRing place23)ˣ)
  have he := hk (weylP place23) (scale t 1) (scale_levelP _ (by simp [t]))
  rw [weylP_scale,hm.2 _ (by simp [scale]),Q.factor_scale] at he
  simp [t,Q.second_neg_one] at he
  exact CharZero.neg_eq_self_iff.mp he

theorem standard_weyl (Q : Param place23) : Q.standard (weylP place23) = 0 :=
  Q.weyl_zero _ Q.standard_mem Q.standard_right

theorem fixed_unique (f : Mat v → ℂ) (hm : f ∈ P.smooth)
    (hk : ∀ g k, k ∈ levelP v → f (g*k) = f g) (g : Mat v) :
    f g = f 1 * P.standard g := by
  rcases lt_or_ge ‖g 1 0‖ ‖g 1 1‖ with h|h
  · obtain ⟨b,k,hb,hk',rfl⟩ := lower_cell g h
    rw [P.standard_cell hb hk',hm.2 b hb,show f k = f 1 by simpa using hk 1 k hk',mul_comm]
  obtain ⟨b,k,hb,hk',rfl⟩ := upper_cell g h
  rw [hk _ _ hk',P.standard_right _ _ hk',hm.2 b hb,P.standard_left b hb]
  by_cases hv : v = place23
  · subst v
    rw [P.weyl_zero _ hm hk,P.standard_weyl,mul_zero,mul_zero]
  have hw := weyl_good hv
  rw [show f (weylP v) = f 1 by simpa using hk 1 _ hw,
    show P.standard (weylP v) = 1 by simpa [P.standard_one] using P.standard_right 1 _ hw,
    mul_one,mul_comm]

end Param

end
end Level23.Adelic.Principal
