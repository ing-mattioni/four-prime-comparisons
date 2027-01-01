module

public import Level23.AdelicExpansion
public import Mathlib.NumberTheory.ModularForms.Bounds

/-!
Weight-one Whittaker expansion for arbitrary positive level. The bound
uses the general cusp-form estimate, independently of eigenform theory.
-/
@[expose] public section
open UpperHalfPlane CongruenceSubgroup Complex Asymptotics
open scoped MatrixGroups Real
namespace Level23.Adelic.LevelN
noncomputable section

variable {N : ℕ} (f : CuspForm (Gamma1 N) 1)

/-- The normalized holomorphic coefficient, zero on nonpositive frequencies. -/
def coeff (n : ℤ) : ℂ :=
  if 0 < n then (qExpansion 1 f).coeff n.natAbs / (√(n.natAbs : ℝ) : ℂ) else 0

theorem coeff_nonpos {n : ℤ} (hn : n ≤ 0) : coeff f n = 0 := ite_eq_right (not_lt.mpr hn)

theorem coeff_nat (n : ℕ) :
    (qExpansion 1 f).coeff n = (√(n : ℝ) : ℂ) * coeff f n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [CuspFormClass.qExpansion_coeff_zero f one_pos (by simp)]
    simp
  simp only [coeff, ite_eq_left (show (0 : ℤ) < n by exact_mod_cast hn), Int.natAbs_natCast]
  exact (mul_div_cancel₀ _ (show (√(n : ℝ) : ℂ) ≠ 0 by exact ofReal_ne_zero.mpr (by positivity))).symm

theorem phase (z : ℍ) (n : ℕ) :
    (Real.exp (-2 * π * (n * z.im)) : ℂ) * exp (2 * π * Complex.I * n * z.re) =
      Function.Periodic.qParam 1 z ^ n := by
  rw [ofReal_exp, ← exp_add, Function.Periodic.qParam, ← exp_nat_mul]
  congr 1
  simp only [ofReal_mul,ofReal_neg,ofReal_ofNat,ofReal_natCast,ofReal_one,div_one]
  rw [← z.re_add_im]
  ring_nf
  rw [I_sq]
  ring

theorem term_nat (z : ℍ) (n : ℕ) :
    coeff f n * Whittaker.W (|((n : ℤ) : ℝ)| * z.im) *
      exp (2 * π * Complex.I * (n : ℤ) * z.re) =
      (√z.im : ℂ) * ((qExpansion 1 f).coeff n * Function.Periodic.qParam 1 z ^ n) := by
  simp only [Int.cast_natCast,Nat.abs_cast,Whittaker.W,Real.sqrt_mul (Nat.cast_nonneg n),
    ofReal_mul,← phase z n,coeff_nat f n]
  ring

variable [NeZero N]

theorem sum_whittaker (z : ℍ) :
    HasSum (fun n : ℤ => coeff f n * Whittaker.W (|(n : ℝ)| * z.im) *
      exp (2 * π * Complex.I * n * z.re)) ((√z.im : ℂ) * f z) := by
  rw [← add_zero ((√z.im : ℂ) * f z)]
  apply HasSum.of_nat_of_neg_add_one
  · have hs := ModularForm.hasSum_qExpansion f one_pos (by simp) z
    exact (hs.mul_left (√z.im : ℂ)).congr_fun (term_nat f z)
  · refine (hasSum_zero (β := ℕ) (α := ℂ)).congr_fun fun n => ?_
    rw [coeff_nonpos _ (by omega),zero_mul,zero_mul]

theorem bound_whittaker : ∃ C : ℝ, ∀ n : ℤ, ‖coeff f n‖ ≤ C := by
  have he := CuspFormClass.qExpansion_isBigO f
  simp only [strictWidthInfty_Gamma1,Int.cast_one,← Real.sqrt_eq_rpow] at he
  obtain ⟨C,hC⟩ := (isBigO_nat_atTop_iff (by
    intro n hn
    obtain rfl : n = 0 := by
      by_contra h
      exact (show 0 < Real.sqrt (n:ℝ) by positivity).ne' hn
    exact CuspFormClass.qExpansion_coeff_zero f one_pos (by simp))).mp he
  refine ⟨max C 0, fun n => ?_⟩
  rcases le_or_gt n 0 with hn|hn
  · rw [coeff_nonpos f hn,norm_zero]; exact le_max_right _ _
  have hn' : 0 < n.natAbs := Int.natAbs_pos.mpr hn.ne'
  rw [coeff,ite_eq_left hn,norm_div,norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine le_trans ((div_le_iff₀ (by positivity)).mpr ?_) (le_max_left _ _)
  simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hC n.natAbs

theorem expansion_classical : Whittaker.Expands f (coeff f) :=
  ⟨coeff_nonpos f le_rfl,bound_whittaker f,fun z => by simpa only [zpow_one] using sum_whittaker f z⟩

end
end Level23.Adelic.LevelN
