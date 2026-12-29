module
public import Level23.Products
public import Level23.Series

@[expose] public section

/-!
A weight-two comparison at level 23. We use two ordinary coefficients to
identify both products, then read off every Hecke coordinate.
-/

open UpperHalfPlane OMA.P_mo_398280_R1_H4 OMA.Mo131814 OMA.S_mo_131814
open Function.Periodic (qParam)

namespace Level23

noncomputable def conv (a d : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, a ij.1 * d ij.2

private theorem series_product {q x y : ℂ} {a d : ℕ → ℂ}
    (h : HasSum (fun n ↦ a n • q ^ n) x) (k : HasSum (fun n ↦ d n • q ^ n) y) :
    HasSum (fun n ↦ conv a d n • q ^ n) (x * y) := by
  have ha := h.summable.norm
  have hd := k.summable.norm
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hd
  rw [h.tsum_eq, k.tsum_eq] at ht
  rw [ht]
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm ha hd).of_norm.hasSum.congr_fun
    fun n ↦ ?_
  simp only [smul_eq_mul, conv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij' : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [← hij', pow_add]
  ring

theorem square_coeff (n : ℕ) : fourierCoeff square n = conv b b n := by
  symm
  exact ModularFormClass.qExpansion_coeff_unique one_pos period23 (f := square)
    (fun z ↦ series_product (b_series z) (b_series z)) n

theorem mixed_coeff (n : ℕ) :
    fourierCoeff mixed n = conv b (fun j ↦ (r2 j : ℂ)) n := by
  symm
  exact ModularFormClass.qExpansion_coeff_unique one_pos period23 (f := mixed)
    (fun z ↦ series_product (b_series z) (t_series z)) n

theorem b_zero : b 0 = 0 := by
  norm_num [b, show r1 0 = 1 from rfl, show r2 0 = 1 from rfl]

theorem b_one : b 1 = 1 := by norm_num [b, r1_1, r2_1]
theorem b_two : b 2 = -1 := by norm_num [b, r1_2, r2_2]

private theorem initial (d : ℕ → ℂ) :
    conv b d 1 = d 0 ∧ conv b d 2 = d 1 - d 0 := by
  simp [conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    b_zero, b_one, b_two, sub_eq_add_neg]

/-- The theta half-difference squared is the squared eta product as a cusp form. -/
theorem square_eq_eta : square = etaCuspForm := by
  have h := etaCusp_coeff etaCuspForm (fun _ ↦ rfl)
  obtain ⟨h1,h2,_⟩ := etaCoeff_values
  apply coeff_ext
  · rw [square_coeff, (initial b).1, b_zero, h, h1, Int.cast_zero]
  · rw [square_coeff, (initial b).2, b_zero, b_one, h, h2, Int.cast_one, sub_zero]

theorem square_eta_pointwise (z : ℍ) :
    fFun z ^ 2 = (ModularForm.eta z * ModularForm.eta (23 * (z : ℂ))) ^ 2 := by
  rw [sq]
  exact congrArg (fun f : S23 ↦ f z) square_eq_eta

/-- The second product is exactly T₂ of the squared eta product. -/
theorem mixed_eq_T2 : mixed = heckeSum 2 (by decide) etaCuspForm := by
  have h := etaCusp_coeff etaCuspForm (fun _ ↦ rfl)
  obtain ⟨h1,h2,h4,_⟩ := etaCoeff_values
  have h0 : r2 0 = 1 := rfl
  apply coeff_ext
  · rw [mixed_coeff, (initial _).1, heckeSum_coeff]
    norm_num [hecke, h0, h, h2]
  · rw [mixed_coeff, (initial _).2, heckeSum_coeff]
    norm_num [hecke, h0, r2_1, h, h1, h4]

/-- Recover both coordinates of the level-23 paper from a single integer series. -/
theorem coordinates (n : ℕ) :
    fourierCoeff mixed n =
      ((etaCoeff (2*n) + (if 2 ∣ n then 2 * etaCoeff (n/2) else 0) : ℤ) : ℂ) ∧
    fourierCoeff square n = (etaCoeff n : ℂ) := by
  have h := etaCusp_coeff etaCuspForm (fun _ ↦ rfl)
  rw [mixed_eq_T2, square_eq_eta, heckeSum_coeff, h n]
  by_cases hn : 2 ∣ n <;> simp [h, hn]

theorem odd_parity (n : ℕ) (hn : ¬2 ∣ n) :
    fourierCoeff square n = (etaCoeff n : ℂ) ∧ (etaCoeff n : ZMod 2) = 0 :=
  ⟨(coordinates n).2, etaCoeff_mod_two n hn⟩

theorem eigenline (φ : ℂ) (hφ : φ ^ 2 = φ + 1) :
    letI : NeZero 23 := ⟨by decide⟩
    ∃ f : LevelCuspForm 23 2, IsNormalizedNewform f ∧
      ∀ n, fourierCoeff f n = fourierCoeff mixed n + φ * fourierCoeff square n := by
  obtain ⟨f,hn,hc⟩ := example_newform (φ - 1) (by linear_combination hφ)
  refine ⟨f,hn,fun n ↦ ?_⟩
  rw [hc, (coordinates n).1, (coordinates n).2]
  simp only [jCoeff, hecke, ne_eq, show ¬(2:ℕ) = 23 by decide, not_false_eq_true,
    true_and, Int.cast_add]
  ring

end Level23
