import Isolated.Obstructions
import Mathlib.Tactic.GRewrite

/-!
# Norm exclusion for the five normalized obstructions

A conjugate satisfying ‖z(z-1)‖ ≥ 1 bounds the two reciprocals and
their signed combinations. The leading term then strictly dominates
the others above a uniform threshold in the parameter A.
-/
noncomputable section
namespace Isolated.Obstructions

private theorem controls {z : ℂ} (hz : 1 ≤ ‖z * (z-1)‖) :
    ‖z⁻¹‖ ≤ 5/3 ∧ ‖(z-1)⁻¹‖ ≤ 5/3 ∧
    ‖(z-1)⁻¹-z⁻¹‖ ≤ 1 ∧ ‖(z-1)⁻¹+z⁻¹‖ ≤ 9/4 := by
  have h0 : z ≠ 0 := by intro h; norm_num [h] at hz
  have h1 : z-1 ≠ 0 := by intro h; norm_num [h] at hz
  let u := z⁻¹
  let v := (z-1)⁻¹
  have hp : ‖u*v‖ ≤ 1 := by
    unfold u v
    rw [← mul_inv, norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have hd : ‖v-u‖ ≤ 1 := by
    rw [show v-u = u*v by unfold u v; field_simp; ring]
    exact hp
  have hu : ‖u‖^2 ≤ 1 + ‖u‖ := by
    rw [← norm_pow, show u^2 = u*v - u*(v-u) by ring]
    grw [norm_sub_le, hp, norm_mul u (v-u), hd]
    simp
  have hv : ‖v‖^2 ≤ 1 + ‖v‖ := by
    rw [← norm_pow, show v^2 = u*v + v*(v-u) by ring]
    grw [norm_add_le, hp, norm_mul v (v-u), hd]
    simp
  have hs : ‖v+u‖^2 ≤ 5 := by
    rw [← norm_pow, show (v+u)^2 = (v-u)^2+4*(u*v) by ring]
    grw [norm_add_le, norm_pow, norm_mul (4:ℂ), hp, hd]
    norm_num
  change ‖u‖ ≤ 5/3 ∧ ‖v‖ ≤ 5/3 ∧ ‖v-u‖ ≤ 1 ∧ ‖v+u‖ ≤ 9/4
  refine ⟨?_,?_,hd,?_⟩
  · nlinarith only [hu]
  · nlinarith only [hv]
  · nlinarith only [hs]

private theorem cubic {A b c d : ℂ} {B C D : ℝ}
    (dom : B*‖A‖^2 + C*‖A‖ + D < ‖A‖^3)
    (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ C) (hd : ‖d‖ ≤ D) :
    A^3 + b*A^2 + c*A + d ≠ 0 := by
  intro h
  have he : A^3 = -(b*A^2 + c*A + d) := by linear_combination h
  have H : ‖A‖^3 ≤ B*‖A‖^2 + C*‖A‖ + D := by
    rw [← norm_pow, he, norm_neg]
    grw [norm_add_le, norm_add_le, norm_mul, norm_mul, norm_pow, hb, hc, hd]
  exact dom.not_ge H

private theorem even_aux {A u v : ℂ} (ha : 21 ≤ ‖A‖) (hu : ‖u‖ ≤ 5/3)
    (hv : ‖v‖ ≤ 5/3) (hd : ‖v-u‖ ≤ 1) (hs : ‖v+u‖ ≤ 9/4) :
    evenPlus A u v ≠ 0 ∧ evenMinus A u v ≠ 0 ∧ evenZero A u v ≠ 0 := by
  have dom : 7*‖A‖^2 + 246*‖A‖ + 120 < ‖A‖^3 := by
    obtain ⟨k,hk,h⟩ := exists_nonneg_add_of_le ha
    rw [← h, ← sub_pos]
    ring_nf
    positivity
  have dom' : 10*‖A‖^2 + 212*‖A‖ + 219 < ‖A‖^3 := by
    obtain ⟨k,hk,h⟩ := exists_nonneg_add_of_le ha
    rw [← h, ← sub_pos]
    ring_nf
    positivity
  unfold evenPlus evenMinus evenZero
  refine ⟨cubic dom ?_ ?_ ?_, cubic dom' ?_ ?_ ?_, cubic dom ?_ ?_ ?_⟩
  · grw [norm_mul, hd]; norm_num
  · grw [norm_add_le, norm_sub_le, norm_add_le, norm_add_le, norm_sub_le]
    simp only [norm_neg, norm_mul, Complex.norm_ofNat, norm_pow, norm_one]
    grw [hu, hv, hd]
    norm_num
  · grw [norm_add_le, norm_add_le, norm_add_le]
    simp only [norm_neg, norm_mul, Complex.norm_ofNat, norm_pow]
    grw [hu, hv, hd]
    norm_num
  · grw [norm_sub_le, norm_mul, hs]; norm_num
  · grw [norm_add_le, norm_sub_le]
    simp only [norm_mul, Complex.norm_ofNat, norm_pow]
    grw [hu, hv]
    norm_num
  · grw [norm_sub_le, norm_sub_le, norm_sub_le]
    simp only [norm_mul, Complex.norm_ofNat, norm_pow]
    grw [hu, hv, hd]
    norm_num
  · grw [norm_mul, hu]; norm_num
  · grw [norm_add_le, norm_sub_le, norm_add_le, norm_sub_le]
    simp only [norm_neg, norm_mul, Complex.norm_ofNat, norm_pow, norm_one]
    grw [hu, hd]
    norm_num
  · grw [norm_sub_le, norm_sub_le]
    simp only [norm_mul, Complex.norm_ofNat, norm_pow]
    grw [hu, hd]
    norm_num

/-- Uniform exclusion for the three even cases. -/
theorem even_ne {A z : ℂ} (ha : 21 ≤ ‖A‖) (hz : 1 ≤ ‖z * (z-1)‖) :
    evenPlus A z⁻¹ (z-1)⁻¹ ≠ 0 ∧ evenMinus A z⁻¹ (z-1)⁻¹ ≠ 0 ∧
    evenZero A z⁻¹ (z-1)⁻¹ ≠ 0 := by
  obtain ⟨hu,hv,hd,hs⟩ := controls hz
  exact even_aux ha hu hv hd hs

private theorem odd_aux {A u v : ℂ} (ha : 11 ≤ ‖A‖) (hu : ‖u‖ ≤ 5/3)
    (hv : ‖v‖ ≤ 5/3) (hd : ‖v-u‖ ≤ 1) :
    oddPlus A u v ≠ 0 ∧ oddZero A u v ≠ 0 := by
  have hc : ‖-1 + 4*v‖ ≤ 8 := by grw [norm_add_le, norm_mul, hv]; norm_num
  have hb : ‖-8*(v-u)+6*v^2‖ ≤ 25 := by
    grw [norm_add_le, norm_mul, norm_mul, norm_pow, hd, hv]
    norm_num
  have hd' : ‖-1-4*v+8*u‖ ≤ 21 := by
    grw [norm_add_le, norm_sub_le, norm_mul, norm_mul, hv, hu]
    norm_num
  unfold oddPlus oddZero
  constructor
  · intro h
    have he : A^2 = -((-1+4*v)*A + (-8*(v-u)+6*v^2)) := by linear_combination h
    have H : ‖A‖^2 ≤ 8*‖A‖+25 := by
      rw [← norm_pow, he, norm_neg]
      grw [norm_add_le, norm_mul, hc, hb]
    nlinarith
  · intro h
    have he : A^2 = -(-1-4*v+8*u) := by linear_combination h
    have H : ‖A‖^2 ≤ 21 := by rwa [← norm_pow, he, norm_neg]
    nlinarith

/-- Uniform exclusion for the two odd cases. -/
theorem odd_ne {A z : ℂ} (ha : 11 ≤ ‖A‖) (hz : 1 ≤ ‖z * (z-1)‖) :
    oddPlus A z⁻¹ (z-1)⁻¹ ≠ 0 ∧ oddZero A z⁻¹ (z-1)⁻¹ ≠ 0 := by
  obtain ⟨hu,hv,hd,_⟩ := controls hz
  exact odd_aux ha hu hv hd

end Isolated.Obstructions
