import Isolated.Power
import Isolated.Double
import Isolated.Envelope

/-!
# Single-trace sufficiency in the progression 12k + 5

The factorization of the symmetric trace at multiples of six leaves a
symmetric power of even degree. Its two-sided envelope controls both
signs of the remaining factor on the tempered interval.
-/
namespace Isolated

private theorem six_step (x : ℝ) (j : ℕ) :
    p x (j+12) = c x 6 * p x (j+6) - p x j := by
  rw [c_six]
  simp only [p]
  ring

/-- Composition formula for a symmetric trace with rank divisible by six. -/
theorem six_trace (x : ℝ) (n : ℕ) :
    p x (6*n+5) = x * (x^2-1) * (x^2-3) * p (c x 6) n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [p]; ring
  | one => norm_num [p,c_six]; ring
  | more n hn hn' =>
    rw [show 6*(n+2)+5=6*n+5+12 by omega, six_step,
      show 6*n+5+6=6*(n+1)+5 by omega, hn', hn, p]
    ring

private theorem six_tempered {x : ℝ} (ht : x^2 ≤ 4) : (c x 6)^2 ≤ 4 := by
  have hh : (c x 6)^2-4 = (x^2-4)*(x*(x^2-3)*(x^2-1))^2 := by
    rw [c_six]
    ring
  exact sub_nonpos.mp (hh.trans_le (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht) (sq_nonneg _)))

private theorem envelope_strict {t u n : ℝ}
    (ht : 0 < t) (ht' : t < 4) (hn : 0 < n)
    (lo : -n/3 ≤ u) (hi : u ≤ n) : (t-3)*u < n := by
  rcases le_total t 3 with h|h
  · have hh := mul_le_mul_of_nonpos_left lo (sub_nonpos.mpr h)
    linarith [mul_pos ht hn]
  · have hh := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h)
    linarith [mul_pos (sub_pos.mpr ht') hn]

/-- On this infinite progression a single trace match forces an ordinary
diagonal place, so every degree passes the all-power comparison. -/
theorem single_five (m : ℕ) (hm : m%12 = 5) (x : ℝ) (h : hit x m) : ordinary x := by
  have ht := one_trace_tempered m (by omega) x h
  by_contra ho
  unfold ordinary at ho
  push_neg at ho
  obtain ⟨h0,h1,h4⟩ := ho
  have hpos := lt_of_le_of_ne (sq_nonneg x) (Ne.symm h0)
  have hn : x * (x^2-1) ≠ 0 :=
    mul_ne_zero (by intro he; simp [he] at h0) (sub_ne_zero.mpr h1)
  obtain ⟨k, rfl⟩ : ∃ k, m = 6*(2*k)+5 := ⟨m/12, by omega⟩
  have hc : cand x (6*(2*k)+5) = x * (x^2-1) * (2*(k:ℝ)+1) := by
    unfold cand interp
    rw [show (6*(2*k)+5)%2 = 1 by omega, six_trace 1]
    norm_num
    ring
  unfold hit at h
  rw [six_trace, hc, mul_assoc (x*(x^2-1))] at h
  obtain ⟨lo,hi⟩ := even_trace_bounds k _ (six_tempered ht)
  exact (envelope_strict hpos (lt_of_le_of_ne ht h4) (by positivity) lo hi).ne
    (mul_left_cancel₀ hn h)

end Isolated
