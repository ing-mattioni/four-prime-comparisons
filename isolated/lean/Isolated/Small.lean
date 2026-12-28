import Isolated.Basic

/-!
# Diagonal orders four and five

The determinant-one symmetric power recurrence gives periods 4, 6, 8 and
10 at the relevant traces. At order four we keep the discrepancy integral
by multiplying by six. It increases by 24 every 24 degrees. At order five
the larger golden-ratio root suffices, even for the odd degrees.
-/

namespace Isolated

private theorem anti (x : ℝ) (d : ℕ) (h0 : p x d = -1)
    (h1 : p x (d+1) = -x) (m : ℕ) : p x (m + d) = -p x m := by
  induction m using Nat.twoStepInduction with
  | zero => simpa [p] using h0
  | one => simpa [p, Nat.add_comm 1 d] using h1
  | more m ih ih' =>
    rw [show m + 2 + d = m + d + 2 by omega, p, p,
      show m + d + 1 = m + 1 + d by omega, ih', ih]
    ring

private theorem reduced (x : ℝ) (d : ℕ) (h0 : p x d = -1)
    (h1 : p x (d+1) = -x) (m : ℕ) : p x m = p x (m % (d+d)) := by
  have shift (r k : ℕ) : p x (r + (d+d)*k) = p x r := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc,
        anti x d h0 h1, anti x d h0 h1, neg_neg, ih]
  simpa only [Nat.mod_add_div] using shift (m % (d+d)) (m / (d+d))

private def q0 (m : ℕ) : ℤ :=
  if m%4 = 0 then 1 else if m%4 = 2 then -1 else 0

private def q1 (m : ℕ) : ℤ :=
  if m%6 < 2 then 1 else if 3 ≤ m%6 ∧ m%6 < 5 then -1 else 0

private def q4 (m : ℕ) : ℤ :=
  if m%8 < 3 then 1 else if 4 ≤ m%8 ∧ m%8 < 7 then -1 else 0

private theorem at_zero (m : ℕ) : p 0 m = (q0 m : ℝ) := by
  have h : p 0 m = p 0 (m % 4) := reduced 0 2 (by norm_num [p]) (by norm_num [p]) m
  rw [h, q0]
  have hs : m % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases m % 4 <;> norm_num [p]

private theorem at_one (m : ℕ) : p 1 m = (q1 m : ℝ) := by
  have h : p 1 m = p 1 (m % 6) := reduced 1 3 (by norm_num [p]) (by norm_num [p]) m
  rw [h, q1]
  have hs : m % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases m % 6 <;> norm_num [p]

private theorem at_four (m : ℕ) (x : ℝ) (hx : x^2 = 2) :
    p x m = x^(m%2) * (q4 m : ℝ) := by
  have h2 : p x 2 = 1 := by rw [p, p, p]; linarith
  have h3 : p x 3 = 0 := by rw [p, h2, p]; ring
  have h4 : p x 4 = -1 := by rw [p, h3, h2]; ring
  have h5 : p x 5 = -x := by rw [p, h4, h3]; ring
  have h6 : p x 6 = -1 := by rw [p, h5, h4]; linarith
  have h7 : p x 7 = 0 := by rw [p, h6, h5]; ring
  have h : p x m = p x (m % 8) := reduced x 4 h4 h5 m
  rw [h, q4, show m%2 = (m%8)%2 by omega]
  have hs : m % 8 < 8 := Nat.mod_lt _ (by decide)
  have a : p x 0 = 1 := by rw [p]
  have b : p x 1 = x := by rw [p]
  interval_cases m % 8 <;> norm_num [a,b,h2,h3,h4,h5,h6,h7]

/-- Six times the candidate minus the actual normalized trace at order four. -/
private def delta (m : ℕ) : ℤ :=
  (m : ℤ) + 1 + (if m % 2 = 0 then 8*q1 m - 3*q0 m else 4*q1 m) - 6*q4 m

private theorem delta_step (m : ℕ) : delta (m + 24) = delta m + 24 := by
  unfold delta q0 q1 q4
  rw [show (m+24)%2 = m%2 by omega, show (m+24)%4 = m%4 by omega,
      show (m+24)%6 = m%6 by omega, show (m+24)%8 = m%8 by omega]
  push_cast
  ring

private theorem delta_test (m : ℕ) :
    0 ≤ delta m ∧ (delta m = 0 ↔ allowed m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 24
    · have hsmall : ∀ i : Fin 24, 0 ≤ delta i ∧ (delta i = 0 ↔ allowed i) := by
        unfold allowed
        decide
      exact hsmall ⟨m,h⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k+24 := ⟨m-24, by omega⟩
      have hk := (ih k (by omega)).1
      rw [delta_step, allowed]
      omega

private theorem delta_real (m : ℕ) :
    (delta m : ℝ) = 6 * (interp m 2 - q4 m) := by
  unfold delta interp
  rw [at_zero, at_one]
  split <;> push_cast <;> ring

/-- At diagonal order four the interpolant matches exactly the listed degrees,
for either sign of the normalized trace. -/
theorem four (m : ℕ) (x : ℝ) (hx : x^2 = 2) :
    p x m = x^(m%2) * interp m 2 ↔ allowed m := by
  have hne : x ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
  rw [at_four m x hx, mul_right_inj' (pow_ne_zero _ hne), ← (delta_test m).2]
  have hr := delta_real m
  constructor
  · intro h
    have hz : (delta m : ℝ) = 0 := by linarith
    exact_mod_cast hz
  · intro h
    rw [h, Int.cast_zero] at hr
    linarith

/-- The order-four discrepancies have a common sign at positive trace. -/
theorem four_le (m : ℕ) (x : ℝ) (hx : x^2 = 2) (hp : 0 < x) :
    p x m ≤ x^(m%2) * interp m 2 := by
  rw [at_four m x hx]
  have h : (0 : ℝ) ≤ delta m := by exact_mod_cast (delta_test m).1
  exact mul_le_mul_of_nonneg_left (by linarith [delta_real m]) (pow_nonneg hp.le _)

private theorem at_five (m : ℕ) (x : ℝ) (hx : x^2 = x+1) (hp : 1 < x) : p x m ≤ x := by
  have h2 : p x 2 = x := by rw [p, p, p]; linarith
  have h3 : p x 3 = 1 := by rw [p, h2, p]; linarith
  have h4 : p x 4 = 0 := by rw [p, h3, h2]; ring
  have h5 : p x 5 = -1 := by rw [p, h4, h3]; ring
  have h6 : p x 6 = -x := by rw [p, h5, h4]; ring
  have h7 : p x 7 = -x := by rw [p, h6, h5]; linarith
  have h8 : p x 8 = -1 := by rw [p, h7, h6]; linarith
  have h9 : p x 9 = 0 := by rw [p, h8, h7]; ring
  have h : p x m = p x (m % 10) := reduced x 5 h5 h6 m
  rw [h]
  have hs : m % 10 < 10 := Nat.mod_lt _ (by decide)
  have a : p x 0 = 1 := by rw [p]
  have b : p x 1 = x := by rw [p]
  interval_cases m % 10 <;> simp only [a,b,h2,h3,h4,h5,h6,h7,h8,h9] <;> linarith

private theorem one_lower (m : ℕ) : -1 ≤ p 1 m := by
  rw [at_one, q1]
  split_ifs <;> norm_num

/-- The positive order-five discrepancy for all even degrees at least six. -/
theorem five (m : ℕ) (hm : 5 ≤ m) (he : m%2 = 0)
    (x : ℝ) (hx : x^2 = x+1) (hp : 1 < x) : p x m < interp m (x^2) := by
  apply lt_of_le_of_lt (at_five m x hx hp)
  have form : interp m (x^2) =
      (2*x+1)/12*((m:ℝ)+1) + (x+2)/3 * p 1 m - (2*x-1)/4 * p 0 m := by
    rw [interp, if_pos he, hx]
    linear_combination (p 0 m / 4 - p 1 m / 3 + ((m:ℝ)+1) / 12) * hx
  rw [form]
  by_cases h : 10 ≤ m
  · have h0 : p 0 m ≤ 1 := by rw [at_zero, q0]; split_ifs <;> norm_num
    have hm' : (10:ℝ) ≤ m := by exact_mod_cast h
    have t1 := mul_nonneg (show 0 ≤ 2*x+1 by linarith) (sub_nonneg.mpr hm')
    have t2 := mul_nonneg (show 0 ≤ x+2 by linarith) (sub_nonneg.mpr (one_lower m))
    have t3 := mul_nonneg (show 0 ≤ 2*x-1 by linarith) (sub_nonneg.mpr h0)
    linarith only [t1,t2,t3]
  · have hm' : m = 6 ∨ m = 8 := by omega
    rcases hm' with rfl | rfl <;> rw [at_zero, at_one] <;> norm_num [q0,q1] <;> linarith

/-- At a positive golden-ratio trace all degrees at least five give a strict
discrepancy. For odd degrees the bound uses only the rank term and p(1) ≥ -1. -/
theorem five_all (m : ℕ) (hm : 5 ≤ m)
    (x : ℝ) (hx : x^2 = x+1) (hp : 1 < x) :
    p x m < x^(m%2) * interp m (x^2) := by
  by_cases he : m%2 = 0
  · rw [he, pow_zero, one_mul]
    exact five m hm he x hx hp
  · apply lt_of_le_of_lt (at_five m x hx hp)
    rw [show m%2 = 1 by omega, pow_one, interp, if_neg he, hx]
    have hm' : (5:ℝ) ≤ m := by exact_mod_cast hm
    have hu : x < 2 := by nlinarith
    have t1 := mul_nonneg (show 0 ≤ x^2 by positivity) (sub_nonneg.mpr hm')
    have t2 := mul_nonneg (show 0 ≤ x*(4-(x+1)) by nlinarith)
      (sub_nonneg.mpr (one_lower m))
    linarith

end Isolated
