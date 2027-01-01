module
public import Level23.DivisorBound

/-!
# The weight-one Whittaker expansion

The unitary normalization puts a factor of √n into the archimedean function.
We show boundedness of the remaining coefficients by pairing divisors and
give the expansion on the whole upper half-plane as a sum over ℤ.
-/

@[expose] public section

open UpperHalfPlane Complex OMA.P_mo_398280_R1_H4
open scoped Real

namespace Level23.Whittaker
noncomputable section

/-- Each complementary pair of divisors has a member at most √n. -/
theorem card_divisors_le (n : ℕ) : n.divisors.card ≤ 2 * n.sqrt := by
  let s := Finset.Ioc 0 n.sqrt
  have hs : s.card = n.sqrt := by simp [s]
  have sub : n.divisors ⊆ s ∪ s.image (n / ·) := by
    intro d hd
    obtain ⟨hdn, hn⟩ := Nat.mem_divisors.mp hd
    have hdpos := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
    rw [Finset.mem_union, Finset.mem_image]
    rcases le_total d (n / d) with h | h
    · left
      exact Finset.mem_Ioc.mpr ⟨hdpos, Nat.le_sqrt.mpr
        ((Nat.mul_le_mul_right d h).trans_eq (Nat.div_mul_cancel hdn))⟩
    · right
      refine ⟨n / d, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, Nat.div_div_self hdn hn⟩
      · exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hdpos
      · exact Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ h).trans_eq (Nat.div_mul_cancel hdn))
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ s.card + s.card := Nat.add_le_add_left Finset.card_image_le _
    _ = _ := by rw [hs, two_mul]

/-- A real-valued bound suited to normalization by √n. -/
theorem norm_e_le (n : ℕ) : ‖(e n : ℂ)‖ ≤ 2 * √(n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [← fromRoots_eq, fromRoots]
  rw [Complex.norm_intCast]
  calc
    _ ≤ (n.divisors.card : ℝ) := by exact_mod_cast divisor_bound n hn
    _ ≤ 2 * (n.sqrt : ℝ) := by exact_mod_cast card_divisors_le n
    _ ≤ _ := by
      gcongr
      apply Real.le_sqrt_of_sq_le
      rw [sq]
      exact_mod_cast Nat.sqrt_le n

/-- The normalized holomorphic coefficients, extended by zero. -/
def c (n : ℤ) : ℂ :=
  if 0 < n then (e n.natAbs : ℂ) / (√(n.natAbs : ℝ) : ℂ) else 0

theorem c_of_nonpos {n : ℤ} (hn : n ≤ 0) : c n = 0 := ite_eq_right (not_lt.mpr hn)

@[simp] theorem c_zero : c 0 = 0 := c_of_nonpos le_rfl

theorem coeff (n : ℕ) : (e n : ℂ) = (√(n : ℝ) : ℂ) * c n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [← fromRoots_eq, fromRoots]
  simp only [c, ite_eq_left (show (0 : ℤ) < n by exact_mod_cast hn), Int.natAbs_natCast]
  exact (mul_div_cancel₀ _ (show (√(n : ℝ) : ℂ) ≠ 0 by exact ofReal_ne_zero.mpr (by positivity))).symm

theorem norm_c_le (n : ℤ) : ‖c n‖ ≤ 2 := by
  rcases le_or_gt n 0 with hn | hn
  · simp [c_of_nonpos hn]
  have hn' : 0 < n.natAbs := Int.natAbs_pos.mpr hn.ne'
  rw [c, ite_eq_left hn, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_iff₀ (by positivity)).mpr (norm_e_le n.natAbs)

/-- The archimedean factor for holomorphic weight one. -/
def W (y : ℝ) : ℝ := √y * Real.exp (-2 * π * y)

private theorem q_factor (z : ℍ) (n : ℕ) :
    (Real.exp (-2 * π * (n * z.im)) : ℂ) * exp (2 * π * Complex.I * n * z.re) =
      Function.Periodic.qParam 1 z ^ n := by
  rw [ofReal_exp, ← exp_add, Function.Periodic.qParam, ← exp_nat_mul]
  congr 1
  simp only [ofReal_mul, ofReal_neg, ofReal_ofNat, ofReal_natCast, ofReal_one, div_one]
  rw [← z.re_add_im]
  ring_nf
  rw [I_sq]
  ring

/-- Reassemble the real decay and the horizontal oscillation. -/
theorem term_nat (z : ℍ) (n : ℕ) :
    c n * W (|((n : ℤ) : ℝ)| * z.im) * exp (2 * π * Complex.I * (n : ℤ) * z.re) =
      (√z.im : ℂ) * ((e n : ℂ) * Function.Periodic.qParam 1 z ^ n) := by
  simp only [Int.cast_natCast, Nat.abs_cast, W, Real.sqrt_mul (Nat.cast_nonneg n),
    ofReal_mul, ← q_factor z n, coeff n]
  ring

/-- The sum over all integers converges unconditionally at every z ∈ ℍ. -/
theorem hasSum (z : ℍ) :
    HasSum (fun n : ℤ ↦ c n * W (|(n : ℝ)| * z.im) * exp (2 * π * Complex.I * n * z.re))
      ((√z.im : ℂ) ^ (1 : ℤ) * fFun z) := by
  rw [zpow_one, ← add_zero ((√z.im : ℂ) * fFun z)]
  apply HasSum.of_nat_of_neg_add_one
  · have hs : HasSum (fun n : ℕ ↦ (e n : ℂ) * Function.Periodic.qParam 1 z ^ n)
        (fFun z) := by
      simpa only [theta_eta_coeff, smul_eq_mul] using b_series z
    exact (hs.mul_left (√z.im : ℂ)).congr_fun (term_nat z)
  · refine (hasSum_zero (β := ℕ) (α := ℂ)).congr_fun fun n ↦ ?_
    rw [c_of_nonpos (by omega), zero_mul, zero_mul]

/-- Specialization of the holomorphic expansion condition to weight one. -/
def Expands (f : ℍ → ℂ) (a : ℤ → ℂ) : Prop :=
  a 0 = 0 ∧ (∃ C, ∀ n, ‖a n‖ ≤ C) ∧
  ∀ z : ℍ, HasSum (fun n : ℤ ↦ a n * W (|(n : ℝ)| * z.im) * exp (2 * π * Complex.I * n * z.re))
    ((√z.im : ℂ) ^ (1 : ℤ) * f z)

theorem expands : Expands fFun c := ⟨c_zero, ⟨2, norm_c_le⟩, hasSum⟩

theorem normal_coeff : (e 1 : ℂ) = 1 ∧ ∃ a : ℤ → ℂ, Expands fFun a ∧
    ∀ n : ℕ, (e n : ℂ) = (√(n : ℝ) : ℂ) * a n :=
  ⟨by simp [e_one], c, expands, coeff⟩

end
end Level23.Whittaker
