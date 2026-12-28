import Isolated.Candidate
import Isolated.Envelope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Locating false positives for the linear Euler coefficient -/
namespace Isolated
open Real

theorem arc_bound (θ : ℝ) : |(2 * cos θ)^2 - 1| ≤ 4 * |θ - π / 3| := by
  have he : (2 * cos θ)^2 - 1 = -4 * sin (θ+π/3) * sin (θ-π/3) := by
    rw [sin_add, sin_sub, cos_pi_div_three]
    have a := sin_sq_add_cos_sq (π/3)
    rw [cos_pi_div_three] at a
    linear_combination sin_sq_add_cos_sq θ - 4 * cos θ ^ 2 * a
  rw [he, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have hs : |sin (θ-π/3)| ≤ |θ-π/3| := abs_sin_le_abs
  simpa only [mul_one] using mul_le_mul
    (mul_le_mul_of_nonneg_left (abs_sin_le_one (θ+π/3)) (by norm_num : (0:ℝ) ≤ 4))
    hs (abs_nonneg _) (by norm_num)

theorem arc_left (θ : ℝ) (hl : π/3 < θ) (hr : θ < π/2) :
    0 < 2 * cos θ ∧ 2 * cos θ < 1 := by
  have h := cos_lt_cos_of_nonneg_of_le_pi (by positivity) (show θ ≤ π by linarith [pi_pos]) hl
  rw [cos_pi_div_three] at h
  have hp := cos_pos_of_mem_Ioo (show θ ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],hr⟩)
  constructor <;> linarith

theorem arc_right (θ : ℝ) (hl : π/4 < θ) (hr : θ < π/3) :
    1 < 2 * cos θ ∧ (2 * cos θ)^2 < 2 := by
  have h := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos]) hr
  have h' := cos_lt_cos_of_nonneg_of_le_pi (by positivity) (show θ ≤ π by linarith [pi_pos]) hl
  rw [cos_pi_div_three] at h
  rw [cos_pi_div_four] at h'
  constructor
  · linarith
  · nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem cp (m : ℕ) : Continuous (fun x : ℝ => p x m) := by
  induction m using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_id
  | more m ih ih' => exact (continuous_id.mul ih').sub ih

private theorem cc (m : ℕ) : Continuous (fun x : ℝ => cand x m) := by
  unfold cand interp
  by_cases he : m%2=0 <;> simp only [he, ↓reduceIte] <;> fun_prop

theorem left_ivt (m : ℕ) (hm : 5 ≤ m) (x y : ℝ) (hx : 0 < x) (hx' : x < 1)
    (hy : 0 < y) (hy' : y < 1) (h : cand x m < p x m) (h' : p y m < cand y m) :
    ∃ z : ℝ, hit z m ∧ ¬ admits z m := by
  obtain ⟨z,⟨ha,hb⟩,hz⟩ := isPreconnected_Ioo.intermediate_value₂
    (show y ∈ Set.Ioo (0:ℝ) 1 from ⟨hy,hy'⟩) (show x ∈ Set.Ioo (0:ℝ) 1 from ⟨hx,hx'⟩)
    (cp m).continuousOn (cc m).continuousOn h'.le h.le
  refine ⟨z,hz,?_⟩
  rintro (hl | (he|he|he) | ⟨he,_⟩) <;> nlinarith

theorem right_ivt (m : ℕ) (hm : 5 ≤ m) (x : ℝ) (hx : 1 < x) (ht : x^2 < 2)
    (h : cand x m < p x m) (hs : p (sqrt 2) m < cand (sqrt 2) m) :
    ∃ y : ℝ, hit y m ∧ ¬ admits y m := by
  have hs2 := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : x ≤ sqrt 2 := by nlinarith [sqrt_nonneg (2:ℝ)]
  obtain ⟨z,⟨ha,hb⟩,hz⟩ := isPreconnected_Icc.intermediate_value₂
    (show sqrt 2 ∈ Set.Icc x (sqrt 2) from ⟨he,le_rfl⟩)
    (show x ∈ Set.Icc x (sqrt 2) from ⟨le_rfl,he⟩)
    (cp m).continuousOn (cc m).continuousOn hs.le h.le
  have hz' : p z m = cand z m := hz
  have hh : z < sqrt 2 := lt_of_le_of_ne hb (by intro eq; rw [eq] at hz'; exact hs.ne hz')
  refine ⟨z,hz,?_⟩
  rintro (hl | (hi|hi|hi) | ⟨hi,_⟩) <;> nlinarith

end Isolated
