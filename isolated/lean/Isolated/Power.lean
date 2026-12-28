import Isolated.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Power traces and diagonal interpolation

The normalized trace of the r-th power is c x r. Integer indices let
us apply a symmetric shift without boundary conditions at zero.
-/
noncomputable section
namespace Isolated
open Polynomial

def c (x : ℝ) (r : ℤ) := (Chebyshev.C ℝ r).eval x

@[simp] theorem c_zero (x : ℝ) : c x 0 = 2 := by simp [c]
@[simp] theorem c_one (x : ℝ) : c x 1 = x := by simp [c]
@[simp] theorem c_neg (x : ℝ) (r : ℤ) : c x (-r) = c x r := by simp [c]
@[simp] theorem two_c (r : ℤ) : c 2 r = 2 := by simp [c]

theorem c_comp (x : ℝ) (i j : ℤ) : c (c x i) j = c (c x j) i := by
  unfold c
  rw [← eval_comp, ← eval_comp, ← Chebyshev.C_mul, ← Chebyshev.C_mul, mul_comm i]

theorem c_step (x : ℝ) (i : ℤ) : c x (i+1) = x*c x i - c x (i-1) := by
  simp only [c, Chebyshev.C_add_one, eval_sub, eval_mul, eval_X]

theorem c_two (x : ℝ) : c x 2 = x^2-2 := by simp [c, Chebyshev.C_two]
theorem c_three (x : ℝ) : c x 3 = x^3-3*x := by
  have h := c_step x 2
  norm_num [c_two] at h
  rw [h]; ring

theorem c_four (x : ℝ) : c x 4 = x^4-4*x^2+2 := by
  have h := c_step x 3
  norm_num [c_two, c_three] at h
  rw [h]; ring

theorem c_five (x : ℝ) : c x 5 = x^5-5*x^3+5*x := by
  have h := c_step x 4
  norm_num [c_three, c_four] at h
  rw [h]; ring

theorem c_six (x : ℝ) : c x 6 = x^6-6*x^4+9*x^2-2 := by
  have h := c_step x 5
  norm_num [c_four, c_five] at h
  rw [h]; ring

private theorem toS (x : ℝ) (m : ℕ) :
    (Chebyshev.S ℝ (m : ℤ)).eval x = p x m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [p]
  | one => simp [p]
  | more m ih ih' =>
    push_cast at ih' ⊢
    rw [Chebyshev.S_add_two, eval_sub, eval_mul, eval_X, ih', ih, p]

theorem p_step (x : ℝ) (m : ℕ) : p x (m+2) = p x m + c x (↑m+2) := by
  have h := congrArg (eval x) (Chebyshev.C_eq_S_sub_X_mul_S ℝ (↑m+2))
  rw [show (m : ℤ)+2-1 = ↑(m+1 : ℕ) by omega,
    show (m : ℤ)+2 = ↑(m+2 : ℕ) by omega, eval_sub, eval_mul, eval_mul, eval_X,
    toS, toS] at h
  norm_num only [eval_ofNat, Nat.cast_add, Nat.cast_ofNat] at h
  unfold c
  rw [h, p]; ring

theorem p_two (m : ℕ) : p 2 m = (m:ℝ)+1 := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [p]
  | one => norm_num [p]
  | more m ih ih' => rw [p, ih', ih]; push_cast; ring

theorem p_sign (x : ℝ) (m : ℕ) : p (-x) m = (-1:ℝ)^(m%2)*p x m := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [p]
  | one => norm_num [p]
  | more m ih ih' =>
    rw [p, p, ih, ih']
    rcases (show m%2 = 0 ∨ m%2 = 1 by omega) with h|h
    · rw [show (m+1)%2 = 1 by omega, show (m+2)%2 = 0 by omega, h]; ring
    · rw [show (m+1)%2 = 0 by omega, show (m+2)%2 = 1 by omega, h]; ring

def cand (x : ℝ) (m : ℕ) := x^(m%2) * interp m (x^2)

def hit (x : ℝ) (m : ℕ) := p x m = cand x m

theorem cand_sign (x : ℝ) (m : ℕ) :
    cand (-x) m = (-1:ℝ)^(m%2)*cand x m := by
  simp only [cand, neg_sq, ← mul_assoc, ← mul_pow, neg_one_mul]

theorem hit_sign (x : ℝ) (m : ℕ) : hit (-x) m ↔ hit x m := by
  unfold hit
  rw [p_sign, cand_sign, mul_right_inj' (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))]

theorem hit_two (m : ℕ) : hit 2 m := by
  unfold hit cand interp
  rw [p_two]
  rcases (show m%2 = 0 ∨ m%2 = 1 by omega) with h|h <;> norm_num [h]; ring

theorem hit_low (x : ℝ) (m : ℕ) (h : m ≤ 4) : hit x m := by
  interval_cases m <;> norm_num [hit, cand, interp, p] <;> ring

def ordinary (x : ℝ) : Prop := x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4

theorem hit_ordinary (x : ℝ) (hx : ordinary x) (m : ℕ) : hit x m := by
  have h1 : hit 1 m := by
    unfold hit cand interp
    split <;> norm_num
  rcases hx with h|h|h
  · have hx0 : x = 0 := by nlinarith
    subst x
    rcases (show m%2 = 0 ∨ m%2 = 1 by omega) with he|he
    · norm_num [hit, cand, interp, he]
    · have h := p_sign 0 m
      norm_num [he] at h
      norm_num [hit, cand, he]; linarith
  · rcases (show x = 1 ∨ x = -1 from eq_or_eq_neg_of_sq_eq_sq x 1 (by rw [h]; norm_num))
      with rfl|rfl
    · exact h1
    · exact (hit_sign 1 m).mpr h1
  · rcases (show x = 2 ∨ x = -2 from eq_or_eq_neg_of_sq_eq_sq x 2 (by norm_num; exact h))
      with rfl|rfl
    · exact hit_two m
    · exact (hit_sign 2 m).mpr (hit_two m)


theorem central_pow {x : ℝ} (h : x^2 = 4) (r : ℤ) : (c x r)^2 = 4 := by
  have hh := c_comp x r 2
  rw [c_two, c_two, h, show (4:ℝ)-2 = 2 by norm_num, two_c] at hh
  linarith

theorem zero_pow {x : ℝ} (h : x^2 = 0) (r : ℤ) :
    (c x r)^2 = 0 ∨ (c x r)^2 = 4 := by
  have hh := central_pow (x := c x 2) (by rw [c_two, h]; norm_num) r
  rw [c_comp, c_two] at hh
  have h0 : (c x r)^2 * ((c x r)^2 - 4) = 0 := by linear_combination hh
  simpa only [mul_eq_zero, sub_eq_zero] using h0

theorem ordinary_pow {x : ℝ} (h : ordinary x) (r : ℤ) : ordinary (c x r) := by
  rcases h with h|h|h
  · rcases zero_pow h r with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · have hh := central_pow (x := c x 3) (by
      rw [c_three, show x^3 - 3*x = -2*x by linear_combination x*h, mul_pow, h]
      norm_num) r
    rw [c_comp, c_three] at hh
    have h0 : ((c x r)^2-1)^2 * ((c x r)^2-4) = 0 := by linear_combination hh
    right
    simpa only [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] using h0
  · exact Or.inr (Or.inr (central_pow h r))

theorem fourth_pow {x : ℝ} (h : x^2 = 2) (r : ℤ) :
    ordinary (c x r) ∨ (c x r)^2 = 2 := by
  have hh := zero_pow (x := c x 2) (by rw [c_two, h]; norm_num) r
  rw [c_comp, c_two] at hh
  rcases hh with h0|h0
  · right
    simpa only [sq_eq_zero_iff, sub_eq_zero] using h0
  · have h1 : (c x r)^2 * ((c x r)^2 - 4) = 0 := by linear_combination h0
    simp only [mul_eq_zero, sub_eq_zero] at h1
    exact Or.inl (h1.imp_right Or.inr)


/-- Every even power trace stays on the same side of 2. -/
theorem c_even (x : ℝ) (k : ℕ) :
    c x (2*↑k+2) - 2 = (x^2-4) * p x k ^ 2 := by
  have hc : c x (2*↑k+2) = c x (↑k+1)^2 - 2 := by
    rw [← c_two (c x (↑k+1))]
    unfold c
    rw [← eval_comp, ← Chebyshev.C_mul, show 2*((k:ℤ)+1) = 2*↑k+2 by ring]
  have hp := congrArg (eval x) (Chebyshev.S_sq_add_S_sq ℝ (k:ℤ))
  have hs := congrArg (eval x) (Chebyshev.C_eq_S_sub_X_mul_S ℝ (↑k+1))
  rw [show (k:ℤ)+1-1 = k by omega] at hs
  rw [show (k:ℤ)+1 = ↑(k+1 : ℕ) by omega] at hp hs
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one,
    eval_ofNat, toS] at hp hs
  rw [hc, show (k:ℤ)+1 = ↑(k+1 : ℕ) by omega]
  unfold c
  rw [hs]
  linear_combination 4*hp

end Isolated
