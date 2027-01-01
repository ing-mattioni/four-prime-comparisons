module
public import Level23.PSCharUnits

/-! The two inducing characters at every finite place. At an unramified
place the two orderings are available. At 23 the first character is trivial
and the second is the ramified quadratic character of conductor exponent one. -/
@[expose] public section
open NumberField OMA.P_mo_398280_R1_H4
open scoped Classical
namespace Level23.Adelic.Principal
noncomputable section

local instance instPrimePSCharBuild (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

variable (v : Place)

def complement (a : ℂ) (ha : ‖a‖ = 1) : (localRing v)ˣ →* ℂ where
  toFun t := centre v t / unram v a ha t
  map_one' := by simp
  map_mul' t s := by rw [map_mul,map_mul,mul_div_mul_comm]

theorem complement_unit (a : ℂ) (ha : ‖a‖ = 1) (hv : v ≠ place23)
    (t : (localRing v)ˣ) (ht : ‖t.val‖ = 1) : complement v a ha t = 1 := by
  change centre v t / unram v a ha t = _
  rw [centre_unit v hv t ht,unram_unit v a ha t ht,div_one]

theorem complement_small (a : ℂ) (ha : ‖a‖ = 1)
    (t : (localRing v)ˣ) (ht : ‖t.val - 1‖ < 1) : complement v a ha t = 1 := by
  change centre v t / unram v a ha t = _
  rw [centre_small v t ht,unram_unit v a ha t (unit_of_small v t ht),div_one]

theorem complement_norm (a : ℂ) (ha : ‖a‖ = 1)
    (t : (localRing v)ˣ) : ‖complement v a ha t‖ = 1 := by
  change ‖centre v t / unram v a ha t‖ = _
  rw [norm_div,centre_norm,unram_norm,div_one]

def Valid (a : ℂ) : Prop :=
  a + (if v = place23 then 0 else Classical.character (prime v) / a) =
    (e (prime v) : ℂ)

theorem exists_valid : ∃ a : ℂ, ‖a‖ = 1 ∧ Valid v a := by
  by_cases hv : v = place23
  · subst v
    exact ⟨1,norm_one,by simp [Valid,prime23,ramified.1]⟩
  obtain ⟨a,b,he,hc,ha,_⟩ :=
    Classical.parameters (prime v) (Rat.HeightOneSpectrum.primesEquiv v).property
  have hn := Complex.norm_eq_one_of_pow_eq_one ha (by decide)
  have han : a ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  exact ⟨a,hn,by rw [Valid,ite_eq_right hv,hc,mul_div_cancel_left₀ _ han,he]⟩

def ofValid (a : ℂ) (ha : ‖a‖ = 1) (h : Valid v a) : Param v where
  first := unram v a ha
  second := complement v a ha
  first_unit := unram_unit v a ha
  second_unit := complement_unit v a ha
  second_small := complement_small v a ha
  first_norm := unram_norm v a ha
  second_norm := complement_norm v a ha
  central t := by
    change unram v a ha t * (centre v t / unram v a ha t) = centre v t
    rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [unram_norm]; exact one_ne_zero))]
  trace := by
    change unram v a ha (uniformizer v) +
      (if v = place23 then 0 else centre v (uniformizer v) / unram v a ha (uniformizer v)) = _
    rw [centre_prime,unram_prime]
    unfold Valid at h
    split <;> simp_all
  first_lc := smooth_of_small v _ (fun t ht => unram_unit v a ha t (unit_of_small v t ht))
  second_lc := smooth_of_small v _ (complement_small v a ha)

def parameter : Param v :=
  ofValid v (exists_valid v).choose (exists_valid v).choose_spec.1 (exists_valid v).choose_spec.2

theorem Param.second_neg_one (P : Param place23) : P.second (-1) = -1 := by
  have h := P.central (-1)
  rw [P.first_unit _ (by simp),one_mul] at h
  exact h.trans centre_neg_one

end
end Level23.Adelic.Principal
