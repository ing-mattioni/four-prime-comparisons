import Isolated.Candidate
import Isolated.Double

/-!
# False positives in odd degree

In degree 2k + 1 the discrepancy, after removing the trace x, is the
difference between p (t - 2) k and its chord at t = 1 and 4, with t = x².
For odd k it changes sign between 0 and 1/4. For k congruent to 0 or 4
modulo 6 it has a double zero at 1. The six-step recurrence determines
the sign of the quotient at 1 and forces another zero on one side of 1.
-/
noncomputable section
namespace Isolated

private theorem odd_factor (x : ℝ) (k : ℕ) :
    p x (2*k+1) = x * p (x^2-2) k := by
  have step (n : ℕ) : p x (n+4) = (x^2-2)*p x (n+2) - p x n := by
    rw [p,p,p]
    ring
  induction k using Nat.twoStepInduction with
  | zero => norm_num [p]
  | one => norm_num [p]; ring
  | more k ih ih' =>
    rw [show 2*(k+2)+1 = 2*k+1+4 by omega, step,
      show 2*k+1+2 = 2*(k+1)+1 by omega, ih', ih, p]
    ring

private def oddF (k : ℕ) (t : ℝ) :=
  p (t-2) k - ((4-t)/3 * p (-1) k + (t-1)/3 * ((k:ℝ)+1))

private theorem odd_discrepancy (k : ℕ) (x : ℝ) :
    p x (2*k+1) - cand x (2*k+1) = x * oddF k (x^2) := by
  unfold cand interp oddF
  rw [odd_factor x k, odd_factor 1 k, show (2*k+1)%2 = 1 by omega]
  norm_num
  ring

private theorem spurious_of_zero {k : ℕ} (hk : 5 ≤ k) {t : ℝ} (ht : 0 < t)
    (ht' : t < 2) (hne : t ≠ 1) (h : oddF k t = 0) :
    ∃ x : ℝ, hit x (2*k+1) ∧ ¬ admits x (2*k+1) := by
  refine ⟨Real.sqrt t, ?_, ?_⟩
  · unfold hit
    rw [← sub_eq_zero, odd_discrepancy, Real.sq_sqrt ht.le, h, mul_zero]
  · unfold admits ordinary
    rw [Real.sq_sqrt ht.le]
    have hn : ¬ 2*k+1 ≤ 4 := by omega
    rintro (he | he | he)
    · contradiction
    · rcases he with he | he | he
      · linarith
      · contradiction
      · linarith
    · linarith [he.1]

private theorem root_between {f : ℝ → ℝ} (hc : Continuous f)
    {a b : ℝ} (hab : a < b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ t, a < t ∧ t < b ∧ f t = 0 := by
  obtain ⟨t, ⟨ht0, ht1⟩, h⟩ := intermediate_value_Icc hab.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f a) (f b) from ⟨ha.le,hb.le⟩)
  exact ⟨t, lt_of_le_of_ne ht0 (by intro e; rw [← e] at h; exact ha.ne h),
    lt_of_le_of_ne ht1 (by intro e; rw [e] at h; exact hb.ne' h), h⟩

private theorem continuous_p_shift (k : ℕ) : Continuous (fun t : ℝ => p (t-2) k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp only [p]; fun_prop
  | one => simp only [p]; fun_prop
  | more k ih ih' => simp only [p]; fun_prop

private theorem period_three (k : ℕ) : p (-1) (k+3) = p (-1) k := by
  rw [p,p]
  ring

private theorem bounded_node (k : ℕ) : -1 ≤ p (-1) k ∧ p (-1) k ≤ 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 3
    · interval_cases k <;> norm_num [p]
    obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3, by omega⟩
    rw [period_three]
    exact ih j (by omega)

private theorem bounded_shift (u : ℝ) (k : ℕ) : (4-u^2)*(p u k)^2 ≤ 4 := by
  have inv : (p u (k+1))^2 + (p u k)^2 - u * p u k * p u (k+1) = 1 := by
    induction k with
    | zero => norm_num [p]; ring
    | succ k ih => rw [p]; linear_combination ih
  linear_combination 4 * inv + sq_nonneg (2*p u (k+1) - u*p u k)

private theorem odd_at_zero (k : ℕ) (hk : 5 ≤ k) :
    (k%2 = 1 → oddF k 0 < 0) ∧ (k%2 = 0 → 0 < oddF k 0) := by
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hlo,hhi⟩ := bounded_node k
  unfold oddF
  rw [zero_sub, p_sign 2, p_two]
  constructor <;> intro he <;> norm_num [he] <;> linarith

private theorem odd_at_quarter (k : ℕ) (hk : 5 ≤ k) (ho : k%2 = 1) :
    0 < oddF k (1/4) := by
  by_cases h : k < 13
  · rcases (show k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 by omega) with rfl|rfl|rfl|rfl <;>
      norm_num [oddF,p]
  have hk' : (13:ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_lt h
  have hb : -9/4 < p (-7/4) k := by nlinarith [bounded_shift (-7/4) k]
  unfold oddF
  rw [show (1:ℝ)/4 - 2 = -7/4 by norm_num]
  linarith [(bounded_node k).2]

private theorem odd_at_seven_quarters (k : ℕ) (hk : 10 ≤ k) :
    oddF k (7/4) < 0 := by
  have hk' : (10:ℝ) ≤ k := by exact_mod_cast hk
  have hb : p (-1/4) k < 2 := by nlinarith [bounded_shift (-1/4) k]
  unfold oddF
  rw [show (7:ℝ)/4 - 2 = -1/4 by norm_num]
  linarith [(bounded_node k).1]


private theorem period_six (k : ℕ) : p (-1) (k+6) = p (-1) k := by
  rw [period_three,period_three]

private theorem at_node (a n : ℕ) : p (-1) (6*n+a) = p (-1) a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 6*(n+1)+a = 6*n+a+6 by omega, period_six, ih]

private theorem odd_step (k : ℕ) (t : ℝ) :
    oddF (k+12) t = 2*oddF (k+6) t - oddF k t +
      (t-1)^2 * (t*(t-4)*(t-3)^2) * p (t-2) (k+6) := by
  have h (u : ℝ) : p u (k+12) - 2*p u (k+6) + p u k =
      (u^2-4)*(u^2-1)^2 * p u (k+6) := by
    simp only [p]
    ring
  unfold oddF
  rw [period_six (k+6),period_six k]
  push_cast
  linear_combination h (t-2)

/-- The quotient by the double zero at t = 1 for k = 6n + a, a = 0 or 4.
The two first values in each progression determine all the others. -/
private def oddResidue (a : ℕ) : ℕ → ℝ → ℝ
  | 0, t => if a = 0 then 0 else t^2-6*t+8
  | 1, t => if a = 0 then t^4-10*t^3+34*t^2-42*t+8 else
      t^8-18*t^7+134*t^6-530*t^5+1186*t^4-1466*t^3+887*t^2-192*t+16
  | n+2, t => 2*oddResidue a (n+1) t - oddResidue a n t +
      t*(t-4)*(t-3)^2 * p (t-2) (6*(n+1)+a)

private theorem odd_residue_factor (a n : ℕ) (ha : a = 0 ∨ a = 4) (t : ℝ) :
    oddF (6*n+a) t = (t-1)^2 * oddResidue a n t := by
  induction n using Nat.twoStepInduction with
  | zero => rcases ha with rfl|rfl <;> norm_num [oddResidue,oddF,p] <;> ring
  | one => rcases ha with rfl|rfl <;> norm_num [oddResidue,oddF,p] <;> ring
  | more n ih ih' =>
    rw [show 6*(n+2)+a=6*n+a+12 by omega, odd_step,
      show 6*n+a+6=6*(n+1)+a by omega, ih',ih,oddResidue]
    ring

private theorem residue_cont (a n : ℕ) : Continuous (oddResidue a n) := by
  change Continuous (fun t => oddResidue a n t)
  induction n using Nat.twoStepInduction with
  | zero => by_cases h : a = 0 <;> simp [oddResidue, h] <;> fun_prop
  | one => by_cases h : a = 0 <;> simp [oddResidue, h] <;> fun_prop
  | more n ih ih' =>
    have hp := continuous_p_shift (6*(n+1)+a)
    unfold oddResidue
    fun_prop

private theorem residue_node (a n : ℕ) : oddResidue a n 1 =
    oddResidue a 0 1 + (n:ℝ)*(oddResidue a 1 1 - oddResidue a 0 1)
      - 6*(n:ℝ)*((n:ℝ)-1)*p (-1) a := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more n ih ih' =>
    conv_lhs => unfold oddResidue
    rw [ih',ih,show (1:ℝ)-2 = -1 by norm_num,at_node]
    push_cast
    ring


private theorem root_of_residue (a n : ℕ) {u v : ℝ} (huv : u < v)
    (hu : 0 < oddResidue a n u) (hv : oddResidue a n v < 0) :
    ∃ t, u < t ∧ t < v ∧ oddResidue a n t = 0 := by
  obtain ⟨t,h₁,h₂,h⟩ := root_between (residue_cont a n).neg huv (neg_lt_zero.mpr hu)
    (neg_pos.mpr hv)
  exact ⟨t,h₁,h₂,neg_eq_zero.mp h⟩

private theorem left_of_one (n : ℕ) (hn : 5 ≤ 6*n+0) :
    ∃ x : ℝ, hit x (2*(6*n+0)+1) ∧ ¬ admits x (2*(6*n+0)+1) := by
  have hf := odd_residue_factor 0 n (Or.inl rfl)
  have h₀ := (odd_at_zero _ hn).2 (by omega)
  rw [hf] at h₀
  norm_num at h₀
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h₁ : oddResidue 0 n 1 < 0 := by
    rw [residue_node]
    norm_num [oddResidue,p]
    nlinarith
  obtain ⟨t,ht,ht',hz⟩ := root_of_residue 0 n zero_lt_one h₀ h₁
  apply spurious_of_zero (t := t) hn ht (by linarith) ht'.ne
  rw [hf,hz,mul_zero]

private theorem right_of_one (n : ℕ) (hn : 5 ≤ 6*n+4) :
    ∃ x : ℝ, hit x (2*(6*n+4)+1) ∧ ¬ admits x (2*(6*n+4)+1) := by
  have hf := odd_residue_factor 4 n (Or.inr rfl)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h₁ : 0 < oddResidue 4 n 1 := by
    rw [residue_node]
    norm_num [oddResidue,p]
    nlinarith
  have hu : oddResidue 4 n (7/4) < 0 := by
    have hu := odd_at_seven_quarters (6*n+4) (by omega)
    rw [hf] at hu
    linarith
  obtain ⟨t,ht,ht',hz⟩ := root_of_residue 4 n (by norm_num) h₁ hu
  apply spurious_of_zero (t := t) hn (by linarith) (by linarith) ht.ne'
  rw [hf,hz,mul_zero]

/-- Every odd degree at least eleven outside 5 mod 12 admits a spurious
first trace. The witnesses here all have 0 < x² < 2 and x² ≠ 1. -/
theorem odd_spurious (m : ℕ) (hm : 11 ≤ m) (ho : m%2 = 1) (hne : m%12 ≠ 5) :
    ∃ x : ℝ, hit x m ∧ ¬ admits x m := by
  obtain ⟨k,rfl⟩ : ∃ k, m = 2*k+1 := ⟨m/2, by omega⟩
  have hk : 5 ≤ k := by omega
  by_cases he : k%2 = 1
  · have hc : Continuous (oddF k) := by
      have hp := continuous_p_shift k
      unfold oddF
      fun_prop
    obtain ⟨t,ht,ht',hz⟩ := root_between hc (by norm_num)
      ((odd_at_zero k hk).1 he) (odd_at_quarter k hk he)
    exact spurious_of_zero hk ht (by linarith) (by linarith) hz
  obtain ⟨n,hn⟩ : ∃ n, k = 6*n+0 ∨ k = 6*n+4 := ⟨k/6, by omega⟩
  rcases hn with rfl|rfl
  · exact left_of_one n hk
  · exact right_of_one n hk

end Isolated
