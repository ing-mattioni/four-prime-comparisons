module
public import Level23.FamClassical
public import Level23.FamConstantExpansion
public import Level23.FamConstantSharp

/-!
The actual Whittaker integrals of the family on the classical section,
and the exact uniform bound on the corresponding normalized coefficients.
-/
@[expose] public section
open UpperHalfPlane Level23.Adelic
open scoped Real
namespace Level23.Artin.CubicFamily
noncomputable section

variable {m : Parameter} (h : System m)

local instance (m : Parameter) : NeZero (level m) := ⟨(level_pos m).ne'⟩

theorem System.whittaker_coeff (n : ℕ) :
    (fourier m (disc m) n : ℂ) = (√(n:ℝ) : ℂ) * LevelN.coeff h.form n := by
  rw [← LevelN.coeff_nat]
  exact (theta_qexpansion m (disc m) n).symm

theorem System.whittaker_norm (n : ℕ) :
    (n:ℝ) * ‖LevelN.coeff h.form n‖ ^ 2 = (fourier m (disc m) n : ℝ) ^ 2 := by
  have he := congrArg (fun z : ℂ => ‖z‖^2) (h.whittaker_coeff n)
  simp only [Complex.norm_intCast,sq_abs,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at he
  exact he.symm

theorem System.whittaker_exceptions (n : ℕ) :
    1 < ‖LevelN.coeff h.form n‖ ↔ (n = 3 ∨ n = 15) ∧ n ∣ m.val := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LevelN.coeff]
  obtain ⟨a,he,_⟩ := normalized_discr m
  rw [← square_exceptions_of_discr m (disc m) he]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : (1:ℝ) < ‖LevelN.coeff h.form n‖ ↔ 1 < ‖LevelN.coeff h.form n‖^2 := by
    constructor <;> intro H <;> nlinarith [norm_nonneg (LevelN.coeff h.form (n:ℤ))]
  rw [hh,← mul_lt_mul_iff_right₀ hn',mul_one,h.whittaker_norm]
  norm_cast

theorem System.whittaker_bound (n : ℤ) :
    3 * ‖LevelN.coeff h.form n‖^2 ≤ 4 := by
  rcases le_or_gt n 0 with hn | hn
  · simp [LevelN.coeff_nonpos _ hn]
  lift n to ℕ using hn.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← mul_le_mul_iff_right₀ hn',mul_left_comm,h.whittaker_norm,mul_comm (n:ℝ)]
  exact_mod_cast square_sharp m (disc m) n

theorem System.whittaker_bound_eq {n : ℕ} (hn : 0 < n) :
    3 * ‖LevelN.coeff h.form n‖^2 = 4 ↔ n = 3 ∧ 3 ∣ m.val := by
  obtain ⟨a,he,_⟩ := normalized_discr m
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← mul_right_inj' hn'.ne',mul_left_comm,h.whittaker_norm,mul_comm (n:ℝ),
    ← square_sharp_of_discr m (disc m) he hn]
  norm_cast

theorem System.whittaker_expansion (z : ℍ) (a : CircleA) :
    HasSum (fun n : ℤ ↦ LevelN.coeff h.form n * Whittaker.W (|(n : ℝ)| * z.im) *
      Complex.exp (2 * π * Complex.I * n * z.re) * additive n a)
      (LevelN.along h.form (join (z.toSL2R : Adelic.G ℝ) 1) a) :=
  LevelN.expansion h.form z a

theorem System.whittaker_product (z : ℍ) (n : ℕ) (hn : n ≠ 0) :
    LevelN.fourier h.form n (join (z.toSL2R : Adelic.G ℝ) 1) = μ.real Set.univ •
      ((√z.im : ℂ) * ((∏ p ∈ n.primeFactors,
        (localTerm (code m (disc m) p) (n.factorization p) : ℂ)) *
        Function.Periodic.qParam 1 z ^ n)) := by
  rw [LevelN.fourier_nat, show (qExpansion 1 h.form).coeff n = (fourier m (disc m) n : ℂ) from
    theta_qexpansion m (disc m) n, fourier_prod m (disc m) hn,Int.cast_prod]

theorem System.whittaker_nonzero (z : ℍ) :
    LevelN.fourier h.form 1 (join (z.toSL2R : Adelic.G ℝ) 1) ≠ 0 :=
  LevelN.fourier_one_ne_zero h.form (theta_normalized m (disc m)) z

end
end Level23.Artin.CubicFamily
