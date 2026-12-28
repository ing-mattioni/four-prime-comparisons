import Isolated.Integral
import Isolated.Conjugate
import Isolated.Normalize
import Isolated.ObstructionNorm

/-!
# Uniform exclusion by a conjugate of the squared trace

The large range begins at even degree 258 and odd degree 67.
No assumption of temperedness or prior algebraicity is needed.
-/
noncomputable section
namespace Isolated
open Obstructions

private theorem away {A : ℂ} (ha : 1 < ‖A‖) :
    A ≠ 0 ∧ A-1 ≠ 0 ∧ A+1 ≠ 0 := by
  refine ⟨?_,?_,?_⟩
  · intro h; norm_num [h] at ha
  · intro h; rw [sub_eq_zero.mp h,norm_one] at ha; exact lt_irrefl _ ha
  · intro h; rw [eq_neg_of_add_eq_zero_left h,norm_neg,norm_one] at ha
    exact lt_irrefl _ ha

/-- An abstract large-degree exclusion from integrality and the auxiliary
equation alone. -/
theorem large_aux (m : ℕ) (he : m%2 = 0 → 258 ≤ m) (ho : m%2 = 1 → 67 ≤ m)
    {t : ℝ} (hint : IsIntegral ℤ (t:ℂ)) (H : auxTwo m t = 0) :
    t = 0 ∨ t = 1 ∨ t = 4 := by
  by_contra! h
  obtain ⟨ht0,ht1,ht4⟩ := h
  obtain ⟨σ,hs⟩ := exists_large_conjugate hint (by exact_mod_cast ht0)
    (by exact_mod_cast ht1)
  let φ := σ.comp Complex.ofRealHom
  have hz : 1 ≤ ‖φ t * (φ t - 1)‖ := hs
  have h0 : φ t ≠ 0 := by intro h; norm_num [h] at hz
  have h1 : φ t-1 ≠ 0 := by intro h; norm_num [h] at hz
  have h4 : 4-φ t ≠ 0 := by
    intro h
    apply ht4
    apply φ.injective
    rw [map_ofNat, sub_eq_zero.mp h]
  have hn (n : ℕ) : (φ t)^n*(4-φ t)*(φ t-1)^4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) h4) (pow_ne_zero _ h1)
  rcases (show m%2=0 ∨ m%2=1 by omega) with e|e
  · obtain ⟨A,B,ha,hb,h⟩ := normalize_even φ m (he e) e H
    obtain ⟨hA,hA',_⟩ := away (by linarith : 1 < ‖A‖)
    obtain ⟨hp,hm,hz'⟩ := even_ne ha hz
    rcases hb with rfl|rfl|rfl
    · rw [plus_ev h0 h1] at h
      exact mul_ne_zero (mul_ne_zero (hn 4) hA) hp h
    · rw [minus_ev h0 h1] at h
      exact mul_ne_zero (mul_ne_zero (hn 4) hA') hm h
    · rw [zero_ev h0 h1] at h
      exact mul_ne_zero (mul_ne_zero (hn 4) hA) hz' h
  · obtain ⟨A,B,ha,hb,h⟩ := normalize_odd φ m (ho e) e H
    obtain ⟨hA,_,hA'⟩ := away (by linarith : 1 < ‖A‖)
    obtain ⟨hp,hz'⟩ := odd_ne ha hz
    rcases hb with rfl|rfl
    · rw [plus_od h0 h1] at h
      exact mul_ne_zero (mul_ne_zero (hn 2) (mul_ne_zero hA hA')) hp h
    · rw [zero_od h0 h1] at h
      exact mul_ne_zero (mul_ne_zero (hn 2) (pow_ne_zero _ hA)) hz' h

theorem large_exclude (m : ℕ) (he : m%2 = 0 → 258 ≤ m) (ho : m%2 = 1 → 67 ≤ m)
    (x : ℝ) (h : p x m = x^(m%2)*interp m (x^2))
    (h' : p (x^2-2) m = (x^2-2)^(m%2)*interp m ((x^2-2)^2)) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 :=
  large_aux m he ho (integral_match m (by omega) x h) (auxTwo_zero m x h h')

end Isolated
