/-
The local logarithm argument adapts the method and part of the proof of
re_log_comb_nonneg' from Mathlib.NumberTheory.LSeries.Nonvanishing,
copyright (c) 2024 Michael Stoll, authors Michael Stoll and David Loeffler.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Level23.ZeroLocation

/-!
The lines bounding the critical strip. Apply the 3, 4, 1 inequality
separately to each residue degree in the cubic Euler factor. A simple
pole at 1 cannot compensate a zero of fourth power at 1 + it.
-/

@[expose] public section

open Complex Filter Topology
namespace Level23
noncomputable section

private def combo (f : ℂ → ℂ) (a z : ℂ) : ℂ :=
  f a ^ 3 * f (a * z) ^ 4 * f (a * z ^ 2)

private lemma combo_mul (f g : ℂ → ℂ) (a z : ℂ) :
    combo (fun u ↦ f u * g u) a z = combo f a z * combo g a z := by
  simp only [combo, mul_pow]
  ring

private def geo (u : ℂ) : ℂ := (1 - u)⁻¹

private lemma geo_log {u : ℂ} (hu : ‖u‖ < 1) : geo u = exp (-log (1 - u)) := by
  have hn : 1 - u ≠ 0 := sub_ne_zero.mpr fun h ↦ hu.ne (by rw [← h, norm_one])
  rw [exp_neg, exp_log hn, geo]

private lemma geo_combo {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    1 ≤ ‖combo geo (a : ℂ) z‖ := by
  have ha : ‖(a : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg ha₀]
  have hb : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hc : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [combo, geo_log ha, geo_log hb, geo_log hc, ← exp_nat_mul, ← exp_nat_mul,
    ← exp_add, ← exp_add, norm_exp, Real.one_le_exp_iff]
  simp only [Nat.cast_ofNat, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  have H := (((hasSum_re <| hasSum_taylorSeries_neg_log ha).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log hb).mul_left 4)).add
    (hasSum_re <| hasSum_taylorSeries_neg_log hc)
  rw [← H.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
    sub_zero, ← mul_div_assoc, ← add_div]
  refine div_nonneg ?_ n.cast_nonneg
  rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
  convert (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
  ring

private lemma geo_combo_degree {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    {z : ℂ} (hz : ‖z‖ = 1) {d : ℕ} (hd : d ≠ 0) :
    1 ≤ ‖combo (fun u ↦ geo (u ^ d)) a z‖ := by
  have h := geo_combo (pow_nonneg ha₀ d) (pow_lt_one₀ ha₀ ha₁ hd)
    (show ‖z ^ d‖ = 1 by rw [norm_pow, hz, one_pow])
  simpa only [combo, mul_pow, ofReal_pow, ← pow_mul, mul_comm 2 d] using h

private def localValue (p : ℕ) (u : ℂ) : ℂ := ((1 - u) * primeDenom p u)⁻¹

private lemma local_combo {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    {z : ℂ} (hz : ‖z‖ = 1) (p : ℕ) [Fact p.Prime] :
    1 ≤ ‖combo (localValue p) a z‖ := by
  have hg := geo_combo ha₀ ha₁ hz
  have hgg : 1 ≤ ‖combo (fun u ↦ geo u * geo u) a z‖ := by
    rw [combo_mul, norm_mul]
    exact one_le_mul_of_one_le_of_one_le hg hg
  rcases HeckeRelation.cubic_data p with
    ⟨_,he,hχ⟩ | ⟨_,he,hχ⟩ | ⟨_,he,hχ⟩ | ⟨_,he,hχ⟩
  · have hf : localValue p = fun u ↦ geo u * geo u * geo u := by
      ext1 u
      simp only [localValue, geo, primeDenom_eq, he, hχ, ← mul_inv]
      congr 1
      push_cast
      ring
    rw [hf, combo_mul, norm_mul]
    exact one_le_mul_of_one_le_of_one_le hgg hg
  · have hf : localValue p = fun u ↦ geo u * geo u := by
      ext1 u
      simp [localValue, geo, primeDenom_eq, he, hχ]
    rw [hf]
    exact hgg
  · have hf : localValue p = fun u ↦ geo u * geo (u ^ 2) := by
      ext1 u
      simp [localValue, geo, primeDenom_eq, he, hχ, sub_eq_add_neg, mul_comm]
    rw [hf, combo_mul, norm_mul]
    exact one_le_mul_of_one_le_of_one_le hg (geo_combo_degree ha₀ ha₁ hz two_ne_zero)
  · have hf : localValue p = fun u ↦ geo (u ^ 3) := by
      ext1 u
      simp only [localValue, geo, primeDenom_eq, he, hχ]
      congr 1
      push_cast
      ring
    rw [hf]
    exact geo_combo_degree ha₀ ha₁ hz (by decide)

private theorem cubicZeta_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ localValue p ((p : ℂ) ^ (-s))) (cubicZeta s) := by
  rw [cubicZeta, etaL_eq_series hs]
  simpa only [localValue, mul_inv] using (riemannZeta_eulerProduct_hasProd hs).mul
    (eta_euler_product hs)

/-- The three-factor inequality for the zeta function of the cubic field. -/
theorem cubicZeta_product_ge_one {x : ℝ} (hx : 1 < x) {t : ℂ} (ht : t.re = 0) :
    1 ≤ ‖cubicZeta x ^ 3 * cubicZeta (x + t) ^ 4 * cubicZeta (x + 2 * t)‖ := by
  have hx₀ : 1 < (x : ℂ).re := hx
  have hx₁ : 1 < ((x : ℂ) + t).re := by simpa [ht] using hx
  have hx₂ : 1 < ((x : ℂ) + 2 * t).re := by simpa [mul_re, ht] using hx
  have h := ((((cubicZeta_hasProd hx₀).pow 3).mul ((cubicZeta_hasProd hx₁).pow 4)).mul
    (cubicZeta_hasProd hx₂)).norm
  refine ge_of_tendsto' h fun S ↦ Finset.one_le_prod₀ fun p _ ↦ ?_
  have hpp : Fact p.val.Prime := ⟨p.property⟩
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hp : 1 < (p : ℝ) := by exact_mod_cast p.property.one_lt
  have ha₀ : 0 ≤ (p : ℝ) ^ (-x) := by positivity
  have ha₁ : (p : ℝ) ^ (-x) < 1 := by
    rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
    exact .inr <| Real.one_lt_rpow hp (lt_trans zero_lt_one hx)
  have hz : ‖(p : ℂ) ^ (-t)‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.property.pos, neg_re, ht, neg_zero, Real.rpow_zero]
  have h₂ : -(2 * t) = (2 : ℕ) * -t := by ring
  simpa only [combo, neg_add, cpow_add _ _ hn, h₂, cpow_nat_mul,
    ofReal_cpow (Nat.cast_nonneg p.val) (-x), ofReal_natCast, ofReal_neg] using
    local_combo ha₀ ha₁ hz p.val

private theorem cubicZeta_limit_of_zero {t : ℂ} (ht : t ≠ 0) (hz : cubicZeta (1 + t) = 0) :
    Tendsto (fun u : ℂ ↦ cubicZeta (1 + u) ^ 3 * cubicZeta (1 + u + t) ^ 4 *
      cubicZeta (1 + u + 2 * t)) (𝓝[≠] 0) (𝓝 0) := by
  have shift : Tendsto (fun u : ℂ ↦ 1 + u) (𝓝[≠] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [id_eq, add_zero] using
        (continuousAt_id.const_add (1 : ℂ)).tendsto.mono_left
          (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact add_ne_left.mpr hu
  have hres : Tendsto (fun u : ℂ ↦ u * cubicZeta (1 + u)) (𝓝[≠] 0) (𝓝 (etaL 1)) := by
    simpa only [Function.comp_def, add_sub_cancel_left] using cubicZeta_residue.comp shift
  have h₁ := cubicZeta_regular (s := 1 + t) (add_ne_left.mpr ht)
  have h₂ := cubicZeta_regular (s := 1 + 2 * t) (add_ne_left.mpr (mul_ne_zero two_ne_zero ht))
  have hd : Tendsto (fun u : ℂ ↦ u⁻¹ * cubicZeta (1 + u + t))
      (𝓝[≠] 0) (𝓝 (deriv cubicZeta (1 + t))) := by
    simpa only [smul_eq_mul, hz, sub_zero, add_right_comm 1 t]
      using h₁.hasDerivAt.tendsto_slope_zero
  have hm : Tendsto (fun u : ℂ ↦ cubicZeta (1 + u) * cubicZeta (1 + u + t))
      (𝓝[≠] 0) (𝓝 (etaL 1 * deriv cubicZeta (1 + t))) := by
    apply (hres.mul hd).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u ≠ 0 := hu
    simp [mul_mul_mul_comm u _ u⁻¹, hu']
  have hc : Tendsto (fun u : ℂ ↦ cubicZeta (1 + u + t)) (𝓝[≠] 0) (𝓝 0) := by
    conv_rhs => rw [← hz]
    exact h₁.continuousAt.tendsto.comp (shift.mono_right nhdsWithin_le_nhds |>.add_const t)
  have hc₂ : Tendsto (fun u : ℂ ↦ cubicZeta (1 + u + 2 * t)) (𝓝[≠] 0)
      (𝓝 (cubicZeta (1 + 2 * t))) :=
    h₂.continuousAt.tendsto.comp (shift.mono_right nhdsWithin_le_nhds |>.add_const _)
  simpa only [mul_pow, mul_zero, zero_mul, mul_assoc, ← pow_succ] using
    (((hm.pow 3).mul hc).mul hc₂)

/-- The cubic zeta function does not vanish on the line Re(s) = 1 away
from its pole. -/
theorem cubicZeta_ne_zero_boundary {s : ℂ} (hs : s.re = 1) (hne : s ≠ 1) :
    cubicZeta s ≠ 0 := by
  intro hz
  let t := s - 1
  have ht : t ≠ 0 := sub_ne_zero.mpr hne
  have ht' : t.re = 0 := by simp [t, hs]
  have hlim := cubicZeta_limit_of_zero ht (by simpa [t] using hz)
  have he : Tendsto (fun u : ℝ ↦ (u : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ofReal_zero] using
        (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact ofReal_ne_zero.mpr (ne_of_gt hu)
  have h : 1 ≤ ‖(0 : ℂ)‖ := by
    apply ge_of_tendsto (hlim.comp he).norm
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 1 < 1 + u := lt_add_of_pos_right _ hu
    simpa only [Function.comp_def, ofReal_add, ofReal_one] using
      cubicZeta_product_ge_one hu' ht'
  norm_num at h

/-- At the pole of cubicZeta the residue identifies the nonzero value
of etaL. Elsewhere on this line use the zeta product inequality. -/
theorem etaL_ne_zero_boundary {s : ℂ} (hs : s.re = 1) : etaL s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hn
  · exact etaL_one_ne_zero
  exact right_ne_zero_of_mul (cubicZeta_ne_zero_boundary hs hn)

/-- No zero of the completion lies on either boundary of the critical strip. -/
theorem completedL_ne_zero_boundary {s : ℂ} (hs : s.re = 0 ∨ s.re = 1) :
    completedL s ≠ 0 := by
  have aux {w : ℂ} (hw : w.re = 1) : completedL w ≠ 0 := by
    intro hz
    exact etaL_ne_zero_boundary hw (by simp [etaL, hz])
  rcases hs with h | h
  · rw [← functional_equation s]
    exact aux (by simp [h])
  · exact aux h

/-- All zeros of the completed eta L-function lie in the open critical strip. -/
theorem completedL_zero_in_open_strip {s : ℂ} (hz : completedL s = 0) :
    0 < s.re ∧ s.re < 1 := by
  obtain ⟨h₀, h₁⟩ := completedL_zero_in_strip hz
  exact ⟨lt_of_le_of_ne h₀ fun h ↦ completedL_ne_zero_boundary (.inl h.symm) hz,
    lt_of_le_of_ne h₁ fun h ↦ completedL_ne_zero_boundary (.inr h) hz⟩

/-- Every eta L-function zero is a trivial zero or a zero of the completion. -/
theorem etaL_zero_iff {s : ℂ} :
    etaL s = 0 ↔ (∃ n : ℕ, s = -(n : ℂ)) ∨ completedL s = 0 := by
  constructor
  · intro h
    by_cases hn : ∃ n : ℕ, s = -(n : ℂ)
    · exact .inl hn
    · have hnone : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h ↦ hn ⟨n,h⟩
      right
      rw [completedL_eq_gamma hnone, h, mul_zero]
  · rintro (⟨n, rfl⟩ | h)
    · exact etaL_trivial_zero n
    · simp [etaL, h]

end
end Level23
