import Isolated.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The first and second trace tests

The double-angle identity and reduction to the auxiliary equation work in every
degree. The six one-trace tests below are sharp at degree eleven, where we
construct a real trace that passes the first comparison but fails the second.
Finally, the first match alone gives a squared-trace bound in every higher degree.
-/

namespace Isolated

/-- A Chebyshev doubling identity, obtained by induction on the recurrence. -/
private theorem doubled (x : ℝ) (m : ℕ) :
    x * p (x^2-2) m = p x m * (2*p x (m+1)-x*p x m) := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [p]; ring
  | one => simp only [p]; ring
  | more m ih ih' =>
    rw [p, show x * ((x^2-2) * p (x^2-2) (m+1) - p (x^2-2) m)
        = (x^2-2)*(x * p (x^2-2) (m+1)) - x * p (x^2-2) m by ring, ih', ih,
      show m+2+1 = m+1+2 by omega]
    simp only [p]
    ring

private theorem trace_invariant (x : ℝ) (m : ℕ) :
    (p x (m+1))^2 + (p x m)^2 - x * p x m * p x (m+1) = 1 := by
  induction m with
  | zero => norm_num [p]; ring
  | succ m ih => rw [p]; linear_combination ih

/-- The two-power identity in the local coefficient test is valid at every
real trace, including x = 0 and x = ±2. -/
theorem two_power_identity (x : ℝ) (m : ℕ) :
    x^2 * (p (x^2-2) m)^2 = 4*(p x m)^2 - (4-x^2)*(p x m)^4 := by
  rw [← mul_pow, doubled]
  linear_combination 4*(p x m)^2 * trace_invariant x m

/-- The expression G of the two-coefficient test, in the variable t = x². -/
noncomputable def auxTwo (m : ℕ) (t : ℝ) : ℝ :=
  (4-t)*t^(2*(m%2))*(interp m t)^4 - 4*t^(m%2)*(interp m t)^2 +
    t*((t-2)^2)^(m%2)*(interp m ((t-2)^2))^2

/-- Two trace matches force the auxiliary equation, without dividing
by any factor that could vanish. -/
theorem auxTwo_zero (m : ℕ) (x : ℝ)
    (h : p x m = x^(m%2)*interp m (x^2))
    (h' : p (x^2-2) m = (x^2-2)^(m%2)*interp m ((x^2-2)^2)) :
    auxTwo m (x^2) = 0 := by
  have H := two_power_identity x m
  rw [h, h'] at H
  unfold auxTwo
  rcases (show m%2=0 ∨ m%2=1 by omega) with he | he <;>
    rw [he] at H ⊢ <;> linear_combination H

/-- Quotients after removal of the interpolation factors in degrees 5–11. -/
noncomputable def lowFactor (m : ℕ) (t : ℝ) : ℝ :=
  match m with
  | 7 => t-1
  | 8 => t-2
  | 9 => (t-2)*(t-1)
  | 10 => (t-2)^2
  | 11 => t^3-5*t^2+7*t-1
  | _ => 1

set_option maxHeartbeats 1500000 in
theorem factor_small (m : ℕ) (hlo : 5 ≤ m) (hhi : m ≤ 11) (x : ℝ) :
    p x m - x^(m%2) * interp m (x^2) =
      x^(2-(m%2)) * (x^2-1) * (x^2-4) * lowFactor m (x^2) := by
  interval_cases m <;> norm_num [p, interp, lowFactor] <;> ring

/-- Complete local first-trace criterion through degree ten. -/
theorem one_trace (m : ℕ) (hlo : 5 ≤ m) (hhi : m ≤ 10) (x : ℝ) :
    p x m = x^(m%2) * interp m (x^2) ↔
      x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 ∨ (x^2 = 2 ∧ allowed m) := by
  rw [← sub_eq_zero, factor_small m hlo (by omega)]
  interval_cases m <;> norm_num [lowFactor, allowed, mul_eq_zero, sub_eq_zero,
    sq_eq_zero_iff, or_assoc] <;> grind

/-- At degree eleven the first trace may match while the second fails,
even for a tempered real diagonal parameter. -/
theorem eleven_counterexample : ∃ x : ℝ, 0 < x ∧ x < 1/2 ∧
    p x 11 = x^(11%2) * interp 11 (x^2) ∧
    p (x^2-2) 11 ≠ (x^2-2)^(11%2) * interp 11 ((x^2-2)^2) := by
  let f : ℝ → ℝ := fun x => lowFactor 11 (x^2)
  have hc : Continuous f := by unfold f lowFactor; fun_prop
  have h0 : f 0 < 0 := by norm_num [f, lowFactor]
  have h1 : 0 < f (1/2) := by norm_num [f, lowFactor]
  obtain ⟨x, ⟨hx0, hx1⟩, h⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/2 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f (1/2)) from ⟨h0.le,h1.le⟩)
  have hxp : 0 < x := lt_of_le_of_ne hx0 (by intro e; rw [← e] at h; exact h0.ne h)
  have hxu : x < 1/2 := lt_of_le_of_ne hx1 (by intro e; rw [e] at h; exact h1.ne' h)
  refine ⟨x,hxp,hxu,?_,?_⟩
  · rw [← sub_eq_zero, factor_small 11 (by decide) (by decide)]
    change lowFactor 11 (x^2) = 0 at h
    rw [h, mul_zero]
  · have hs : x^2 < 1/4 := by nlinarith
    have hg : 3 < (x^2-2)^2 := by nlinarith [sq_nonneg (x^2)]
    have hg' : (x^2-2)^2 < 4 := by
      have hp : 0 < x^2 := by positivity
      nlinarith [mul_lt_mul_of_pos_left hs hp]
    have pos (t : ℝ) (ht : 3 < t) : 0 < lowFactor 11 t := by
      change 0 < t^3-5*t^2+7*t-1
      nlinarith [mul_nonneg (show 0 ≤ t by linarith) (sq_nonneg (t-5/2))]
    rw [← sub_ne_zero, factor_small 11 (by decide) (by decide)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (show x^2-2 ≠ 0 by linarith))
      (show (x^2-2)^2-1 ≠ 0 by linarith)) (sub_ne_zero.mpr hg'.ne)) (pos _ hg).ne'

/-! ## A single trace confines the parameter to the tempered interval

Multiplying each discrepancy by the parity factor once more removes the
choice of sign of the trace. The second difference along each parity then
has a source term controlled by the leading coefficient of interpolation.
-/

private noncomputable def lead (m : ℕ) : ℝ :=
  if m%2 = 0 then p 0 m/4 - p 1 m/3 + ((m:ℝ)+1)/12
  else -p 1 m/3 + ((m:ℝ)+1)/6

private theorem lead_nonneg (m : ℕ) (hm : 7 ≤ m) : 0 ≤ lead m := by
  have h0 : -1 ≤ p 0 m := by
    nlinarith [trace_invariant 0 m, sq_nonneg (p 0 (m+1))]
  have h1 : p 1 m ≤ 5/4 := by
    nlinarith [trace_invariant 1 m, sq_nonneg (2*p 1 (m+1)-p 1 m)]
  have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
  unfold lead
  split <;> linarith

private noncomputable def diff (x : ℝ) (m : ℕ) : ℝ :=
  x^(m%2) * (p x m - x^(m%2) * interp m (x^2))

private theorem step_two (x : ℝ) (m : ℕ) :
    p x (m+4) = (x^2-2) * p x (m+2) - p x m := by
  rw [p,p,p]
  ring

private theorem diff_step (x : ℝ) (n : ℕ) :
    diff x (n+4) + diff x n - (x^2-2)*diff x (n+2) =
      x^2 * (x^2-1) * (x^2-4) * lead (n+2) := by
  unfold diff lead interp
  rw [step_two x n, step_two 0 n, step_two 1 n,
    show (n+2)%2 = n%2 by omega, show (n+4)%2 = n%2 by omega]
  rcases (show n%2=0 ∨ n%2=1 by omega) with he | he <;> norm_num [he] <;> ring

private theorem diff_positive (x : ℝ) (hx : 4 < x^2) (m : ℕ) (hm : 5 ≤ m) :
    0 < diff x m ∧ diff x m < diff x (m+2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 7
    · have hp : 0 < x^2 * (x^2-1) * (x^2-4) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      have hd : diff x m = x^2 * (x^2-1) * (x^2-4) := by
        unfold diff
        rw [factor_small m hm (by omega)]
        interval_cases m <;> norm_num [lowFactor]; ring
      refine ⟨hd.symm ▸ hp, ?_⟩
      rcases (show m = 5 ∨ m = 6 by omega) with rfl | rfl
      · have he : diff x (5+2) = diff x 5 * (x^2-1) := by
          rw [hd]; unfold diff
          rw [factor_small 7 (by decide) (by decide)]
          norm_num [lowFactor]
          ring
        rw [he, hd]
        exact lt_mul_of_one_lt_right hp (by linarith)
      · have he : diff x (6+2) = diff x 6 * (x^2-2) := by
          rw [hd]; unfold diff
          rw [factor_small 8 (by decide) (by decide)]
          norm_num [lowFactor]
        rw [he, hd]
        exact lt_mul_of_one_lt_right hp (by linarith)
    · obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2, by omega⟩
      obtain ⟨hp, hlt⟩ := ih n (by omega) (by omega)
      have hq := hp.trans hlt
      have hs := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg x)
        (show 0 ≤ x^2-1 by linarith)) (show 0 ≤ x^2-4 by linarith))
        (lead_nonneg (n+2) (by omega))
      rw [← diff_step] at hs
      refine ⟨hq, ?_⟩
      change diff x (n+2) < diff x (n+4)
      linarith [mul_pos (show 0 < x^2-4 by linarith) hq]

/-- Every single match of degree five or higher at a real diagonal trace
forces the squared trace into [0,4], with no prior temperedness assumption. -/
theorem one_trace_tempered (m : ℕ) (hm : 5 ≤ m) (x : ℝ)
    (h : p x m = x^(m%2)*interp m (x^2)) : x^2 ≤ 4 := by
  by_contra! hbad
  have hp := (diff_positive x hbad m hm).1
  unfold diff at hp
  rw [h, sub_self, mul_zero] at hp
  exact lt_irrefl _ hp

end Isolated
