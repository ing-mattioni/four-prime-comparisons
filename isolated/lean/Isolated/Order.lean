import Isolated.Euler

/-! # Squared traces and the order of the eigenvalue ratio

The parameter is a determinant-one pair of complex numbers with real
trace. The conclusions use only explicit small powers of their ratio,
so parameters of infinite order are also covered.
-/
noncomputable section
namespace Isolated.Parameter
variable {x : ℝ} {a b : ℂ}

private theorem ratio_eq (hmul : a*b = 1) (hadd : a+b = (x:ℂ)) :
    a/b ≠ 0 ∧ (a/b)*((x:ℂ)^2) = (a/b+1)^2 := by
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hb : b ≠ 0 := right_ne_zero_of_mul_eq_one hmul
  refine ⟨div_ne_zero ha hb, ?_⟩
  rw [← hadd]
  field_simp
  linear_combination (a+b)^2 * hmul

private theorem nodes {r : ℂ} (hr : r ≠ 0) (h : r * (x:ℂ)^2 = (r+1)^2) :
    (x^2 = 0 ↔ r+1 = 0) ∧ (x^2 = 1 ↔ r^2+r+1 = 0) ∧
    (x^2 = 4 ↔ r-1 = 0) ∧ (x^2 = 2 ↔ r^2+1 = 0) := by
  have H (k : ℝ) : x^2 = k ↔ (r+1)^2-r*(k:ℂ) = 0 := by
    rw [← h, ← mul_sub, mul_eq_zero, or_iff_right hr, sub_eq_zero, ← Complex.ofReal_pow,
      Complex.ofReal_inj]
  rw [H 0, H 1, H 4, H 2]
  push_cast
  rw [show (r+1)^2-r*1 = r^2+r+1 by ring, show (r+1)^2-r*4 = (r-1)^2 by ring,
      show (r+1)^2-r*2 = r^2+1 by ring]
  simp only [mul_zero, sub_zero, sq_eq_zero_iff, iff_self, and_self]

theorem ordinary_iff (hmul : a*b = 1) (hadd : a+b = (x:ℂ)) :
    ordinary x ↔ ((a/b)^1=1 ∨ (a/b)^2=1 ∨ (a/b)^3=1) := by
  obtain ⟨hr,h⟩ := ratio_eq hmul hadd
  obtain ⟨h0,h1,h4,_⟩ := nodes hr h
  generalize a/b = r at *
  rw [ordinary,h0,h1,h4,pow_one,← sub_eq_zero (a := r^2),← sub_eq_zero (a := r^3),
    show r^2-1=(r-1)*(r+1) by ring, show r^3-1=(r-1)*(r^2+r+1) by ring,
    mul_eq_zero,mul_eq_zero,sub_eq_zero]
  tauto

theorem fourth_iff (hmul : a*b = 1) (hadd : a+b = (x:ℂ)) :
    x^2=2 ↔ ((a/b)^4=1 ∧ (a/b)^2≠1) := by
  obtain ⟨hr,h⟩ := ratio_eq hmul hadd
  rw [(nodes hr h).2.2.2]
  generalize a/b = r
  rw [← sub_eq_zero (a := r^4), show r^4-1 = (r^2-1)*(r^2+1) by ring,
    mul_eq_zero,sub_eq_zero]
  constructor
  · intro h0
    exact ⟨Or.inr h0, fun h1 => by rw [h1] at h0; norm_num at h0⟩
  · exact fun ⟨hp,hn⟩ => hp.resolve_left hn

theorem paired_fifth {z : ℝ} (hmul : a*b = 1) (hadd : a+b = (x:ℂ))
    (hp : paired x z) : (a/b)^5=1 ∧ a/b ≠ 1 := by
  obtain ⟨hr,h⟩ := ratio_eq hmul hadd
  have hx : x^4-3*x^2+1 = 0 := by
    linear_combination x^2 * hp.2 - (x*z-1)*hp.1
  have hc : (x:ℂ)^4-3*(x:ℂ)^2+1 = 0 := by exact_mod_cast hx
  generalize a/b = r at *
  have h5 : r^4+r^3+r^2+r+1=0 := by
    linear_combination r^2 * hc - (r*(x:ℂ)^2 + (r+1)^2 - 3*r)*h
  constructor
  · linear_combination (r-1)*h5
  · intro he
    rw [he] at h5
    norm_num at h5

end Isolated.Parameter
