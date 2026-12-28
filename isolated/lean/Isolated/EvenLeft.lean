import Isolated.Arc

/-!
# False positives for a first trace in even degree, on 0 < x < 1

One angle is π/2 − π/(m+1). The other is just to the right of π/3,
chosen according to m modulo 6. At these angles the sine numerator
attains opposite extrema, while the interpolating trace lies on the
strictly opposite side of the corresponding symmetric trace.
-/

namespace Isolated
open Real

private theorem left_one_values (m : ℕ) :
    (-1 ≤ p 1 m ∧ p 1 m ≤ 1) ∧ (m%6 = 0 → p 1 m = 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 6
    · interval_cases m <;> norm_num [p]
    obtain ⟨k,rfl⟩ : ∃ k, m = k+6 := ⟨m-6, by omega⟩
    have s (n : ℕ) : p 1 (n+3) = -p 1 n := by rw [p,p]; ring
    rw [show k+6 = k+3+3 by omega, s, s, neg_neg, show (k+3+3)%6 = k%6 by omega]
    exact ih _ (by omega)

private theorem left_zero_sign (m : ℕ) :
    (m%4=0 → p 0 m = 1) ∧ (m%4=2 → p 0 m = -1) := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [p]
  | one => norm_num [p]
  | more m ih _ =>
    rw [p,zero_mul,zero_sub]
    constructor
    · intro h
      rw [ih.2 (by omega),neg_neg]
    · intro h
      rw [ih.1 (by omega)]

private theorem left_shift (m : ℕ) (he : m%2=0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 3*π/2 ∧ sin (((m:ℝ)+1)*(π/3) + δ) = 1 := by
  have H := pi_pos
  rcases (show m%6=0 ∨ m%6=2 ∨ m%6=4 by omega) with h|h|h
  · have hm : (m:ℝ) = 6*((m/6:ℕ):ℝ) := by exact_mod_cast (show m=6*(m/6) by omega)
    refine ⟨π/6,by positivity,by linarith,?_⟩
    rw [hm, show (6*((m/6:ℕ):ℝ)+1)*(π/3)+π/6 = π/2+((m/6:ℕ):ℝ)*(2*π) by ring,
      sin_add_nat_mul_two_pi,sin_pi_div_two]
  · have hm : (m:ℝ) = 6*((m/6:ℕ):ℝ)+2 := by exact_mod_cast (show m=6*(m/6)+2 by omega)
    refine ⟨3*π/2,by positivity,le_rfl,?_⟩
    rw [hm, show (6*((m/6:ℕ):ℝ)+2+1)*(π/3)+3*π/2 =
      (π/2+2*π)+((m/6:ℕ):ℝ)*(2*π) by ring,
      sin_add_nat_mul_two_pi,sin_add_two_pi,sin_pi_div_two]
  · have hm : (m:ℝ) = 6*((m/6:ℕ):ℝ)+4 := by exact_mod_cast (show m=6*(m/6)+4 by omega)
    refine ⟨5*π/6,by positivity,by linarith,?_⟩
    rw [hm, show (6*((m/6:ℕ):ℝ)+4+1)*(π/3)+5*π/6 =
      (π/2+2*π)+((m/6:ℕ):ℝ)*(2*π) by ring,
      sin_add_nat_mul_two_pi,sin_add_two_pi,sin_pi_div_two]

private theorem left_cand (m : ℕ) (he : m%2=0) (x : ℝ) :
    cand x m = p 0 m + (p 1 m - p 0 m)*x^2 +
      (((m:ℝ)+1)/12+p 0 m/4-p 1 m/3)*x^2*(x^2-1) := by
  simp [cand,interp,he]
  ring

private theorem left_upper (m : ℕ) (hm : 11 ≤ m) (he : m%2=0)
    (hz : p 0 m = 1 ∨ p 0 m = -1) (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    cand x m < 1 := by
  have hm' : (11:ℝ) ≤ m := by exact_mod_cast hm
  have h0 : p 0 m ≤ 1 ∧ -1 ≤ p 0 m := by rcases hz with h|h <;> rw [h] <;> norm_num
  have h1 := (left_one_values m).1.2
  have ht : 0 < 1-x^2 := by nlinarith
  have ha : 0 < ((m:ℝ)+1)/12+p 0 m/4-p 1 m/3 := by linarith
  rw [left_cand m he]
  linarith only [mul_le_mul_of_nonneg_right h0.1 ht.le,
    mul_le_mul_of_nonneg_right h1 (sq_nonneg x),
    mul_pos (mul_pos ha (sq_pos_of_pos hx)) ht]

private theorem left_lower_pos (m : ℕ) (hm : 11 ≤ m) (he : m%2=0)
    (hz : p 0 m = 1) (x : ℝ) (hx : 0 < x)
    (hsmall : x*((m:ℝ)+1) ≤ 8) : -1 < cand x m := by
  have hm' : (11:ℝ) ≤ m := by exact_mod_cast hm
  have hb := (left_one_values m).1
  have h2 : x ≤ 2/3 := by nlinarith
  have h3 : x^2 ≤ 4/9 := by nlinarith
  let a := ((m:ℝ)+1)/12+1/4-p 1 m/3
  have ha : 0 < a := by unfold a; linarith
  have hau : a ≤ ((m:ℝ)+8)/12 := by unfold a; linarith
  rw [left_cand m he,hz]
  change -1 < 1 + (p 1 m - 1)*x^2 + a*x^2*(x^2-1)
  linarith only [mul_le_mul_of_nonneg_right hb.1 (sq_nonneg x),
    mul_le_mul_of_nonneg_right hsmall hx.le,
    mul_le_mul_of_nonneg_right hau (sq_nonneg x),
    mul_nonneg ha.le (show 0 ≤ x^4 by positivity), h2, h3]

private theorem left_lower_neg (m : ℕ) (he : m%2=0)
    (hz : p 0 m = -1) (hb : p 1 m = 1) (x : ℝ) (hx : 0 < x) (hx' : x < 1)
    (hsmall : (1-x^2)*((m:ℝ)+1) < 24) : -1 < cand x m := by
  have ht : 0 < 1-x^2 := by nlinarith
  have h : 0 < 2 - (((m:ℝ)+1)/12+(-1)/4-1/3)*(1-x^2) := by linarith
  rw [left_cand m he,hz,hb]
  linarith only [mul_pos (sq_pos_of_pos hx) h]

private theorem peak_to_left (m : ℕ) (hm : 11 ≤ m) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ x*((m:ℝ)+1) ≤ 8 ∧
      (p 0 m = 1 → p x m ≤ -1) ∧ (p 0 m = -1 → 1 ≤ p x m) := by
  let n := (m:ℝ)+1
  have hn : 12 ≤ n := by unfold n; linarith [show (11:ℝ) ≤ m by exact_mod_cast hm]
  have np : 0 < n := by linarith
  let θ := π/2-π/n
  have hl : π/3 < θ := by
    have hu : π/n < π/6 := (div_lt_iff₀ np).mpr (by nlinarith [pi_pos])
    unfold θ
    linarith
  have hr : θ < π/2 := sub_lt_self _ (by positivity)
  have hc := arc_left θ hl hr
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have h0 := sine_formula m (π/2)
  rw [cos_pi_div_two,mul_zero,sin_pi_div_two,mul_one] at h0
  have hs' := sine_formula m θ
  rw [show ((m:ℝ)+1)*θ = ((m:ℝ)+1)*(π/2)-π by
    change n*(π/2-π/n) = n*(π/2)-π
    rw [mul_sub,mul_div_cancel₀ _ np.ne'], sin_sub_pi, ← h0] at hs'
  refine ⟨_,hc.1,hc.2,?_,?_,?_⟩
  · change 2*cos (π/2-π/n)*n ≤ 8
    rw [cos_pi_div_two_sub]
    have h := (le_div_iff₀ np).mp (sin_le (show 0 ≤ π/n by positivity))
    linarith [pi_le_four]
  · intro h
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [hs',h]
    linarith [sin_le_one θ]
  · intro h
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [hs',h]
    linarith [sin_le_one θ]

private theorem peak_from_third (m : ℕ) (hm : 11 ≤ m)
    (δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 3*π/2) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (1-x^2)*((m:ℝ)+1) ≤ 4*δ ∧
      (sin (((m:ℝ)+1)*(π/3)+δ) = 1 → 1 ≤ p x m) ∧
      (sin (((m:ℝ)+1)*(π/3)+δ) = -1 → p x m ≤ -1) := by
  let n := (m:ℝ)+1
  have hn : 12 ≤ n := by unfold n; linarith [show (11:ℝ) ≤ m by exact_mod_cast hm]
  have np : 0 < n := by linarith
  let θ := π/3+δ/n
  have hl : π/3 < θ := lt_add_of_pos_right _ (by positivity)
  have hr : θ < π/2 := by
    have hu' : δ/n < π/6 := (div_lt_iff₀ np).mpr (by nlinarith [pi_pos])
    unfold θ
    linarith
  have hc := arc_left θ hl hr
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have hs' := sine_formula m θ
  rw [show ((m:ℝ)+1)*θ = ((m:ℝ)+1)*(π/3)+δ by
    change n*(π/3+δ/n) = n*(π/3)+δ
    rw [mul_add,mul_div_cancel₀ _ np.ne']] at hs'
  refine ⟨_,hc.1,hc.2,?_,?_,?_⟩
  · have hb := arc_bound θ
    rw [show θ-π/3 = δ/n by unfold θ; ring,abs_of_pos (by positivity : 0 < δ/n),
      ← mul_div_assoc] at hb
    exact (le_div_iff₀ np).mp (by linarith [(abs_le.mp hb).1])
  · intro h
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [hs',h,one_mul]
    exact sin_le_one θ
  · intro h
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [hs',h]
    linarith [sin_le_one θ]

theorem even_left_spurious (m : ℕ) (hm : 11 ≤ m) (hr : m%4=0 ∨ m%12=6) :
    ∃ x : ℝ, hit x m ∧ ¬ admits x m := by
  obtain ⟨x,hx,hx',hsmall,hp,hn⟩ := peak_to_left m hm
  have he : m%2=0 := by omega
  rcases hr with h|h
  · have hz := (left_zero_sign m).1 h
    obtain ⟨δ,hd,hu,hs⟩ := left_shift m he
    obtain ⟨y,hy,hy',_,hu',_⟩ := peak_from_third m hm δ hd hu
    exact left_ivt m (by omega) y x hy hy' hx hx'
      ((left_upper m hm he (Or.inl hz) y hy hy').trans_le (hu' hs))
      ((hp hz).trans_lt (left_lower_pos m hm he hz x hx hsmall))
  · have hz := (left_zero_sign m).2 (by omega)
    have hb := (left_one_values m).2 (by omega)
    have hs : sin (((m:ℝ)+1)*(π/3)+7*π/6) = -1 := by
      have hh : (m:ℝ) = 6*((m/6:ℕ):ℝ) := by exact_mod_cast (show m=6*(m/6) by omega)
      rw [hh, show (6*((m/6:ℕ):ℝ)+1)*(π/3)+7*π/6 =
        (π/2+π)+((m/6:ℕ):ℝ)*(2*π) by ring,
        sin_add_nat_mul_two_pi,sin_add_pi,sin_pi_div_two]
    obtain ⟨y,hy,hy',hyb,_,hl⟩ := peak_from_third m hm (7*π/6)
      (by positivity) (by linarith [pi_pos])
    exact left_ivt m (by omega) x y hx hx' hy hy'
      ((left_upper m hm he (Or.inr hz) x hx hx').trans_le (hn hz))
      ((hl hs).trans_lt (left_lower_neg m he hz hb y hy hy' (by linarith [pi_le_four])))

end Isolated
