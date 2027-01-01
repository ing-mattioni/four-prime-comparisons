module
public import Level23.PSChar

/-! Unramified unitary characters and the local central character. -/
@[expose] public section
open NumberField OMA.P_mo_398280_R1_H4 Filter Topology
open scoped Classical
namespace Level23.Adelic.Principal
noncomputable section

local instance instPrimePSCharUnits (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

variable (v : Place)

theorem unit_of_small (t : (localRing v)ˣ) (ht : ‖t.val - 1‖ < 1) : ‖t.val‖ = 1 := by
  simpa using Padic.norm_eq_of_norm_sub_lt_right
    (show ‖t.val - 1‖ < ‖(1 : localRing v)‖ by simpa using ht)

theorem smooth_of_small (χ : (localRing v)ˣ →* ℂ)
    (h : ∀ t : (localRing v)ˣ, ‖t.val - 1‖ < 1 → χ t = 1) : IsLocallyConstant χ := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  have hc : Continuous (fun x : (localRing v)ˣ => ‖(x * t⁻¹).val - 1‖) := by
    fun_prop
  have ho : ∀ᶠ x in 𝓝 t, ‖(x * t⁻¹).val - 1‖ < 1 :=
    (isOpen_lt hc continuous_const).mem_nhds (by simp)
  filter_upwards [ho] with x hx
  calc χ x = χ ((x * t⁻¹) * t) := by simp
       _ = χ t := by rw [map_mul,h _ hx,one_mul]

def unram (a : ℂ) (ha : ‖a‖ = 1) : (localRing v)ˣ →* ℂ where
  toFun t := a ^ t.val.valuation
  map_one' := by rw [Units.val_one,Padic.valuation_one,zpow_zero]
  map_mul' t s := by
    have han : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
    rw [Units.val_mul, Padic.valuation_mul t.ne_zero s.ne_zero,zpow_add₀ han]

theorem unram_unit (a : ℂ) (ha : ‖a‖ = 1) (t : (localRing v)ˣ) (ht : ‖t.val‖ = 1) :
    unram v a ha t = 1 := by
  have hp : (prime v : ℝ) ≠ 1 := by
    exact_mod_cast (Rat.HeightOneSpectrum.primesEquiv v).property.ne_one
  rw [Padic.norm_eq_zpow_neg_valuation t.ne_zero,zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) hp,
    neg_eq_zero] at ht
  change a ^ t.val.valuation = 1
  rw [ht,zpow_zero]

theorem unram_prime (a : ℂ) (ha : ‖a‖ = 1) :
    unram v a ha (uniformizer v) = a := by
  change a ^ (uniformizer v).val.valuation = _
  rw [uniformizer_val,Padic.valuation_p,zpow_one]

theorem unram_norm (a : ℂ) (ha : ‖a‖ = 1) (t : (localRing v)ˣ) :
    ‖unram v a ha t‖ = 1 := by
  change ‖a ^ t.val.valuation‖ = _
  rw [norm_zpow,ha,one_zpow]

def centre : (localRing v)ˣ →* ℂ where
  toFun t := omegaP v (fromPadic v t)
  map_one' := by simp [omegaP]
  map_mul' t s := by simp [omegaP]

theorem centre_unit (hv : v ≠ place23) (t : (localRing v)ˣ) (ht : ‖t.val‖ = 1) :
    centre v t = 1 := by
  apply omega_unramified hv
  change ‖(toPadic v (fromPadic v t)).val‖ = _
  rw [toPadic_fromPadic,ht]

theorem centre_small (t : (localRing v)ˣ) (ht : ‖t.val - 1‖ < 1) : centre v t = 1 := by
  have hn := unit_of_small v t ht
  by_cases hv : v = place23
  · subst v
    apply omega_congruence
    · change ‖(toPadic place23 (fromPadic place23 t)).val‖ = _
      rw [toPadic_fromPadic,hn]
    change ‖(toPadic place23 (fromPadic place23 t)).val - 1‖ ≤ _
    rw [toPadic_fromPadic,show (23 : localRing place23) = (prime place23 : localRing place23)
      by exact_mod_cast prime23.symm,Padic.norm_p]
    simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (t.val - 1) 0).mp (by simpa using ht)
  exact centre_unit v hv t hn

theorem centre_prime : centre v (uniformizer v) =
    if v = place23 then 1 else Classical.character (prime v) := by
  have he : fromPadic v (uniformizer v) = localPrime v := by
    apply Units.ext
    apply (pad v).injective
    change (toPadic v (fromPadic v (uniformizer v))).val = (toPadic v (localPrime v)).val
    rw [toPadic_fromPadic,toPadic_localPrime]
  change omegaP v (fromPadic v (uniformizer v)) = _
  rw [he,omegaP,omega_prime]

theorem centre_norm (t : (localRing v)ˣ) : ‖centre v t‖ = 1 :=
  omega_unitary (IdeleClassGroup.ofAdicCompletion ℤ ℚ v (fromPadic v t))

theorem centre_neg_one : centre place23 (-1) = -1 := by
  change omegaP place23 (fromPadic place23 (-1)) = _
  have he : fromPadic place23 (-1) = -1 := by
    apply Units.ext
    simp [fromPadic]
  rw [he,omegaP,omega_ramified]

end
end Level23.Adelic.Principal
