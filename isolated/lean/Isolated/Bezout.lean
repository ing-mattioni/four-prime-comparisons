import Isolated.Double

/-!
# Exact two-trace tests through degree sixteen

Write f(x²) = x^(m % 2) (pₘ(x) − x^(m % 2) Iₘ(x²)). A match at the first
two powers gives f(t) = f((t−2)²) = 0. For each degree beyond the single-trace
range we exhibit an integral Bézout identity with only admissible roots on
its left. SymPy supplied the coefficients by the extended Euclidean algorithm.
Lean checks each identity by polynomial normalization over ℝ, including the
identification of f with the original trace discrepancy.
-/

namespace Isolated

set_option maxHeartbeats 1500000

private theorem test11 (x : ℝ)
    (h : p x 11 = x^(11%2)*interp 11 (x^2))
    (h' : p (x^2-2) 11 = (x^2-2)^(11%2)*interp 11 ((x^2-2)^2)) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 := by
  let f : ℝ → ℝ := fun t => t * (t-4) * (t-1) * (t^3 - 5*t^2 + 7*t - 1)
  have hf (y : ℝ) (hy : p y 11 = y^(11%2)*interp 11 (y^2)) : f (y^2) = 0 := by
    have e : f (y^2) = y^(11%2) * (p y 11 - y^(11%2)*interp 11 (y^2)) := by
      norm_num [f,p,interp]
      ring
    rw [e, hy, sub_self, mul_zero]
  have bez (t : ℝ) :
      44 * (t*(t - 4)*(t - 1)) =
        (t^8 - 26*t^7 + 249*t^6 - 1198*t^5 + 3205*t^4 - 4888*t^3 + 4151*t^2 - 1808*t + 352) * f t +
        (-t^2 + 12*t - 3) * f ((t-2)^2) := by
    unfold f
    ring
  have H := bez (x^2)
  rw [hf x h, hf _ h', mul_zero, mul_zero, add_zero] at H
  norm_num [mul_eq_zero, sub_eq_zero, sq_eq_zero_iff] at H ⊢
  grind

private theorem test12 (x : ℝ)
    (h : p x 12 = x^(12%2)*interp 12 (x^2))
    (h' : p (x^2-2) 12 = (x^2-2)^(12%2)*interp 12 ((x^2-2)^2)) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 := by
  let f : ℝ → ℝ := fun t => t * (t-4) * (t-1) * (t^3 - 6*t^2 + 11*t - 5)
  have hf (y : ℝ) (hy : p y 12 = y^(12%2)*interp 12 (y^2)) : f (y^2) = 0 := by
    have e : f (y^2) = y^(12%2) * (p y 12 - y^(12%2)*interp 12 (y^2)) := by
      norm_num [f,p,interp]
      ring
    rw [e, hy, sub_self, mul_zero]
  have bez (t : ℝ) :
      14 * (t*(t - 4)*(t - 1)) =
        (-2*t^8 + 30*t^7 - 181*t^6 + 559*t^5 - 925*t^4 + 764*t^3 - 221*t^2 - 30*t + 14) * f t +
        (2*t^2 - 4*t - 1) * f ((t-2)^2) := by
    unfold f
    ring
  have H := bez (x^2)
  rw [hf x h, hf _ h', mul_zero, mul_zero, add_zero] at H
  norm_num [mul_eq_zero, sub_eq_zero, sq_eq_zero_iff] at H ⊢
  grind

private theorem test13 (x : ℝ)
    (h : p x 13 = x^(13%2)*interp 13 (x^2))
    (h' : p (x^2-2) 13 = (x^2-2)^(13%2)*interp 13 ((x^2-2)^2)) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 := by
  let f : ℝ → ℝ := fun t => t * (t-4) * (t-1) * ((t - 1)*(t^3 - 6*t^2 + 10*t - 2))
  have hf (y : ℝ) (hy : p y 13 = y^(13%2)*interp 13 (y^2)) : f (y^2) = 0 := by
    have e : f (y^2) = y^(13%2) * (p y 13 - y^(13%2)*interp 13 (y^2)) := by
      norm_num [f,p,interp]
      ring
    rw [e, hy, sub_self, mul_zero]
  have bez (t : ℝ) :
      36 * (t*(t - 4)*(t - 1)^2) =
        (-5*t^9 + 93*t^8 - 737*t^7 + 3249*t^6 - 8722*t^5 + 14648*t^4 - 15182*t^3 + 9204*t^2 - 2934*t + 414) * f t +
        (5*t^2 - 13*t + 4) * f ((t-2)^2) := by
    unfold f
    ring
  have H := bez (x^2)
  rw [hf x h, hf _ h', mul_zero, mul_zero, add_zero] at H
  norm_num [mul_eq_zero, sub_eq_zero, sq_eq_zero_iff] at H ⊢
  grind

private theorem test14 (x : ℝ)
    (h : p x 14 = x^(14%2)*interp 14 (x^2))
    (h' : p (x^2-2) 14 = (x^2-2)^(14%2)*interp 14 ((x^2-2)^2)) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 := by
  let f : ℝ → ℝ := fun t => t * (t-4) * (t-1) * (t^4 - 8*t^3 + 22*t^2 - 23*t + 7)
  have hf (y : ℝ) (hy : p y 14 = y^(14%2)*interp 14 (y^2)) : f (y^2) = 0 := by
    have e : f (y^2) = y^(14%2) * (p y 14 - y^(14%2)*interp 14 (y^2)) := by
      norm_num [f,p,interp]
      ring
    rw [e, hy, sub_self, mul_zero]
  have bez (t : ℝ) :
      22 * (t*(t - 4)*(t - 1)) =
        (8*t^10 - 174*t^9 + 1633*t^8 - 8641*t^7 + 28260*t^6 - 58881*t^5 + 77712*t^4 - 62627*t^3 + 28742*t^2 - 6778*t + 682) * f t +
        (-8*t^3 + 54*t^2 - 103*t + 36) * f ((t-2)^2) := by
    unfold f
    ring
  have H := bez (x^2)
  rw [hf x h, hf _ h', mul_zero, mul_zero, add_zero] at H
  norm_num [mul_eq_zero, sub_eq_zero, sq_eq_zero_iff] at H ⊢
  grind

private theorem test15 (x : ℝ)
    (h : p x 15 = x^(15%2)*interp 15 (x^2))
    (h' : p (x^2-2) 15 = (x^2-2)^(15%2)*interp 15 ((x^2-2)^2)) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 := by
  let f : ℝ → ℝ := fun t => t * (t-4) * (t-1) * ((t - 1)*(t^4 - 8*t^3 + 21*t^2 - 18*t + 1))
  have hf (y : ℝ) (hy : p y 15 = y^(15%2)*interp 15 (y^2)) : f (y^2) = 0 := by
    have e : f (y^2) = y^(15%2) * (p y 15 - y^(15%2)*interp 15 (y^2)) := by
      norm_num [f,p,interp]
      ring
    rw [e, hy, sub_self, mul_zero]
  have bez (t : ℝ) :
      54 * (t*(t - 4)*(t - 1)^2) =
        (86*t^11 - 2099*t^10 + 22530*t^9 - 139637*t^8 + 551394*t^7 - 1443044*t^6 + 2521434*t^5 - 2888969*t^4 + 2074628*t^3 - 862815*t^2 + 185184*t - 17118) * f t +
        (-86*t^3 + 551*t^2 - 916*t + 53) * f ((t-2)^2) := by
    unfold f
    ring
  have H := bez (x^2)
  rw [hf x h, hf _ h', mul_zero, mul_zero, add_zero] at H
  norm_num [mul_eq_zero, sub_eq_zero, sq_eq_zero_iff] at H ⊢
  grind

private theorem test16 (x : ℝ)
    (h : p x 16 = x^(16%2)*interp 16 (x^2))
    (h' : p (x^2-2) 16 = (x^2-2)^(16%2)*interp 16 ((x^2-2)^2)) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 ∨ x^2 = 2 := by
  let f : ℝ → ℝ := fun t => t * (t-4) * (t-1) * ((t - 2)*(t^4 - 8*t^3 + 21*t^2 - 19*t + 4))
  have hf (y : ℝ) (hy : p y 16 = y^(16%2)*interp 16 (y^2)) : f (y^2) = 0 := by
    have e : f (y^2) = y^(16%2) * (p y 16 - y^(16%2)*interp 16 (y^2)) := by
      norm_num [f,p,interp]
      ring
    rw [e, hy, sub_self, mul_zero]
  have bez (t : ℝ) :
      32 * (t*(t - 4)*(t - 2)*(t - 1)) =
        (-5*t^11 + 113*t^10 - 1112*t^9 + 6242*t^8 - 21981*t^7 + 50269*t^6 - 74657*t^5 + 69915*t^4 - 38768*t^3 + 11466*t^2 - 1564*t + 80) * f t +
        (5*t^3 - 28*t^2 + 41*t - 3) * f ((t-2)^2) := by
    unfold f
    ring
  have H := bez (x^2)
  rw [hf x h, hf _ h', mul_zero, mul_zero, add_zero] at H
  norm_num [mul_eq_zero, sub_eq_zero, sq_eq_zero_iff] at H ⊢
  grind


/-- Two equalities force an admissible diagonal trace in every degree
from 5 through 16, including all four exceptional degrees. -/
theorem two_trace_through_sixteen (m : ℕ) (hlo : 5 ≤ m) (hhi : m ≤ 16) (x : ℝ)
    (h : p x m = x^(m%2)*interp m (x^2))
    (h' : p (x^2-2) m = (x^2-2)^(m%2)*interp m ((x^2-2)^2)) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 ∨ (x^2 = 2 ∧ allowed m) := by
  by_cases hm : m ≤ 10
  · exact (one_trace m hlo hm x).mp h
  have hn : 11 ≤ m := by omega
  interval_cases m <;> norm_num only [allowed,
    or_false, or_true, and_true, and_false]
  · exact test11 x h h'
  · exact test12 x h h'
  · exact test13 x h h'
  · exact test14 x h h'
  · exact test15 x h h'
  · exact test16 x h h'

end Isolated
