module
public import Level23.UniPSTransport

/-! Recovering the trace of the inducing characters from a nonzero section
of level K₁ and its Hecke eigenvalue, without hypotheses on the characters. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical
namespace Level23.Adelic.Uniform
noncomputable section

open Principal (Mat sections multiplier evalChar LocalChar trivialOnUnits)
open Orbit (sqrtP sqrtP_sq)

local instance instPrimeUniPSProfile (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

namespace NewSection
variable {v : Place} {χ ψ : LocalChar v}

private theorem scale_value (f : sections χ ψ) (x y : (localRing v)ˣ) (g : Mat v) :
    f.val (scale x y * g) = χ x * ψ y *
      ((Real.sqrt ‖x.val‖ : ℂ) / (Real.sqrt ‖y.val‖ : ℂ)) * f.val g := by
  rw [f.property.2 _ (by simp [scale])]
  simp [multiplier,scale]

private theorem sqrt_nonzero (v : Place) : sqrtP v ≠ 0 := by
  intro he
  have hh := sqrtP_sq v
  rw [he,zero_pow (by decide)] at hh
  exact (Nat.cast_ne_zero.mpr (Orbit.hpv v).ne_zero) hh.symm

variable [Spec v] (f : sections χ ψ)

theorem central (hn : f ≠ 0)
    (hc : ∀ t g, f.val (g * scalar2 t) = centre v t * f.val g)
    (t : (localRing v)ˣ) : χ t * ψ t = centre v t := by
  obtain ⟨g,hg⟩ : ∃ g, f.val g ≠ 0 := by
    by_contra! h
    exact hn (Subtype.ext (funext h))
  have he := hc t g
  have ht := (Real.sqrt_pos.mpr (norm_pos_iff.mpr t.ne_zero)).ne'
  rw [scalar2,← Matrix.GeneralLinearGroup.scalar_commute] at he
  change f.val (scalar2 t * g) = _ at he
  rw [scalar2_scaleP,scale_value,div_self (Complex.ofReal_ne_zero.mpr ht),mul_one] at he
  exact mul_right_cancel₀ hg he

variable (hk : ∀ g k, k ∈ levelP v → f.val (g*k) = f.val g)

include hk in
theorem unramified_first (h : f.val 1 ≠ 0) : trivialOnUnits χ := by
  intro t ht
  have he := hk 1 (scale t 1) (scale_levelP _ ht)
  rw [one_mul,← mul_one (scale t 1),scale_value] at he
  apply mul_right_cancel₀ h
  simpa [ht] using he

include hk in
theorem unramified_second (h : f.val (weylP v) ≠ 0) : trivialOnUnits ψ := by
  intro t ht
  have he := hk (weylP v) (scale t 1) (scale_levelP _ ht)
  rw [weylP_scale,scale_value] at he
  apply mul_right_cancel₀ h
  simpa [ht] using he

include hk in
theorem opposite_support (hn : f ≠ 0) (h : f.val 1 = 0) :
    f.val (weylP v) ≠ 0 ∧ bad v := by
  have hw : f.val (weylP v) ≠ 0 := by
    intro hz
    apply hn
    apply Subtype.ext
    funext g
    change f.val g = 0
    rcases lt_or_ge ‖g 1 0‖ ‖g 1 1‖ with hg | hg
    · obtain ⟨b,k,hb,hk',rfl⟩ := lower_cell g hg
      rw [f.property.2 _ hb,show f.val k = f.val 1 by simpa using hk 1 k hk',h,mul_zero]
    obtain ⟨b,k,hb,hk',rfl⟩ := upper_cell g hg
    rw [hk _ _ hk',f.property.2 _ hb,hz,mul_zero]
  refine ⟨hw,?_⟩
  by_contra hv
  exact hw (by simpa [h] using hk 1 _ (weyl_good hv))

private theorem upper_shift (i : Fin (prime v)) :
    f.val (primeShift v (upIndex v i)) = χ (uniformizer v) / sqrtP v * f.val 1 := by
  have hb : (upper (-(i.val : localRing v))) 1 0 = 0 := by simp [upper]
  have hu : multiplier χ ψ (upper (-(i.val : localRing v))) = 1 := by
    simp [multiplier,upper,evalChar]
  rw [prime_up,f.property.2 _ hb,hu,one_mul,
    ← mul_one (scale (uniformizer v) 1),scale_value]
  simp [sqrtP,uniformizer_val,Padic.norm_p,Real.sqrt_inv,div_eq_mul_inv]

private theorem lower_shift (h : ¬bad v ∨ (none : Option (Fin (prime v))).isSome) :
    f.val (primeShift v ⟨none,h⟩) = ψ (uniformizer v) * sqrtP v * f.val 1 := by
  rw [prime_down,← mul_one (scale 1 (uniformizer v)),scale_value]
  simp [sqrtP,uniformizer_val,Padic.norm_p,Real.sqrt_inv]

variable (he : ∀ g, ∑ i : Ixp v, f.val (g * primeShift v i) = sqrtP v * eigen v * f.val g)

include he in
theorem trace_first (h : f.val 1 ≠ 0) :
    χ (uniformizer v) + (if bad v then 0 else ψ (uniformizer v)) = eigen v := by
  have hh := he 1
  simp only [one_mul] at hh
  rw [split_sum _ _ _ _ (upper_shift f) (lower_shift f),← sqrtP_sq] at hh
  apply mul_left_cancel₀ (sqrt_nonzero v)
  apply mul_right_cancel₀ h
  rw [← hh]
  have hq := sqrt_nonzero v
  split <;> field_simp
  ring

/- For nonzero residue representatives the lower row is (p,−i), so the
Weyl translate of that summand belongs to the identity cell. -/
include hk in
private theorem other_terms (h : f.val 1 = 0) (i : Fin (prime v)) (hi : i ≠ 0) :
    f.val (weylP v * primeShift v (upIndex v i)) = 0 := by
  have hn : ‖(i.val : localRing v)‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Orbit.hpv v).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))) i.isLt))
  have hl : ‖(weylP v * primeShift v (upIndex v i)) 1 0‖ <
      ‖(weylP v * primeShift v (upIndex v i)) 1 1‖ := by
    rw [weylP_left,weylP_left,prime_up]
    simp [Matrix.mul_apply,Fin.sum_univ_two,upper,scale,hn]
    exact Padic.norm_p_lt_one
  obtain ⟨b,k,hb,hk',hg⟩ := lower_cell _ hl
  rw [hg,f.property.2 _ hb,show f.val k = f.val 1 by simpa using hk 1 k hk',h,mul_zero]

include hk he in
theorem trace_second (h : f.val 1 = 0) (hw : f.val (weylP v) ≠ 0) (hv : bad v) :
    ψ (uniformizer v) + (if bad v then 0 else χ (uniformizer v)) = eigen v := by
  have hh := he (weylP v)
  have hz : upper (0 : localRing v) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper]
  have hx : primeShift v (upIndex v 0) = scale (uniformizer v) 1 := by
    simp [prime_up,hz]
  rw [Fintype.sum_eq_single (upIndex v 0),hx,weylP_scale,scale_value] at hh
  · rw [ite_eq_left hv,add_zero]
    apply mul_right_cancel₀ (sqrt_nonzero v)
    apply mul_right_cancel₀ hw
    rw [mul_comm (eigen v),← hh]
    simp [sqrtP,uniformizer_val,Padic.norm_p,Real.sqrt_inv]
  rintro ⟨_|i,hi⟩ hn
  · simp [hv] at hi
  exact other_terms f hk h i (fun e => hn (by subst i; rfl))

end NewSection
end
end Level23.Adelic.Uniform
