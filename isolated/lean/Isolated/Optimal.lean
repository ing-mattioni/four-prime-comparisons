import Isolated.Prefix
import Isolated.EvenLeft
import Isolated.EvenRight
import Isolated.OddSpurious

/-! # Exact length of the initial segment for one symmetric power -/
noncomputable section
namespace Isolated

/-- A false positive in every remaining degree. -/
theorem spurious (m : ℕ) (hm : 11 ≤ m) (hne : m%12 ≠ 5) :
    ∃ x : ℝ, hit x m ∧ ¬ admits x m := by
  by_cases ho : m%2 = 1
  · exact odd_spurious m hm ho hne
  by_cases hl : m%4 = 0 ∨ m%12 = 6
  · exact even_left_spurious m hm hl
  · exact even_right_spurious m hm (by omega)

/-- Exact first-trace criterion on the real diagonal. -/
theorem single_iff (m : ℕ) :
    (∀ x : ℝ, hit x m → admits x m) ↔ m ≤ 10 ∨ m%12 = 5 := by
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨x,hx,hx'⟩ := spurious m (by omega) hbad.2
    exact hx' (h x hx)
  · rintro (hl|he) x hx
    · by_cases hm : m ≤ 4
      · exact Or.inl hm
      have hh := (one_trace m (by omega) hl x).mp hx
      unfold admits ordinary
      tauto
    · exact Or.inr (Or.inl (single_five m he x hx))

namespace Parameter
open Euler

/-- In the degrees requiring two coefficients, a single diagonal pair of
unit eigenvalues works simultaneously at every nonzero common scale. -/
theorem tempered_witness (m : ℕ) (hm : 11 ≤ m) (hne : m%12 ≠ 5) :
    ∃ (x : ℝ) (u : Pair x), 0 < x^2 ∧ x^2 < 4 ∧ IsIntegral ℤ (x:ℂ) ∧
      ‖u.a‖ = 1 ∧ ‖u.b‖ = 1 ∧ ∀ b : ℂ, b ≠ 0 →
      (poly (scale b (sym u m))).coeff 1 =
        (poly (scale b (row u u (Fusion.v m)))).coeff 1 ∧
      (poly (scale b (sym u m))).coeff 2 ≠
        (poly (scale b (row u u (Fusion.v m)))).coeff 2 ∧
      ¬ (scale b (sym u m)).Perm (scale b (row u u (Fusion.v m))) := by
  obtain ⟨x,h,h'⟩ := spurious m hm hne
  have ht := one_trace_tempered m (by omega) x h
  obtain ⟨u,ha,hb⟩ := unit_pair x ht
  have hx : ¬ ordinary x := fun ho => h' (Or.inr (Or.inl ho))
  have hl := lt_of_le_of_ne (sq_nonneg x) (fun e => hx (Or.inl e.symm))
  have hu := lt_of_le_of_ne ht (fun e => hx (Or.inr (Or.inr e)))
  obtain ⟨f,hf,hfx⟩ := match_monic m (by omega) x h
  exact ⟨x,u,hl,hu,⟨f,hf,hfx⟩,ha,hb,fun b hn =>
    ⟨(diagonal_prefix hn u m).mpr h, quadratic_mismatch hn u m h h',
      fun he => h' ((diagonal_perm hn u m).mp he)⟩⟩

/-- For any fixed nonzero scale, this is the minimum uniform prefix length
over aligned pairs. It concerns a single, specified candidate. -/
theorem optimal_prefix {b : ℂ} (hb : b ≠ 0) (m k : ℕ) :
    sufficesAt b m k ↔ threshold m ≤ k := by
  refine ⟨?_,enough hb m k⟩
  intro h
  by_cases hm : m ≤ 4
  · simp [threshold,hm]
  have hk : k ≠ 0 := by
    intro he
    subst k
    exact need_positive hb m (by omega) h
  rw [threshold, if_neg hm, count]
  split
  · omega
  · rename_i hbad
    by_contra! hk'
    obtain ⟨x,u,_,_,_,_,_,hw⟩ := tempered_witness m (by omega) (by omega)
    obtain ⟨h1,_,hne⟩ := hw b hb
    apply hne
    apply h u u (Or.inl rfl)
    intro i hi
    have hi' : i ≤ 1 := by omega
    interval_cases i
    · simp
    · exact h1

theorem one_coefficient_iff {b : ℂ} (hb : b ≠ 0) (m : ℕ) :
    sufficesAt b m 1 ↔ m ≤ 10 ∨ m%12 = 5 := by
  rw [optimal_prefix hb]
  unfold threshold count
  split_ifs <;> omega

end Parameter
end Isolated
