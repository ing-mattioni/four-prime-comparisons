import Isolated.Large
import Isolated.Finite
import Isolated.Candidate

/-!
# An all-degree two-trace test

Finite certificates handle the gaps between the exact low-degree
classification and the parity-specific cutoffs of the conjugate proof.
-/
noncomputable section
namespace Isolated
open Filter

theorem two_trace_high (m : ℕ) (hm : 17 ≤ m) (x : ℝ)
    (h : p x m = x^(m%2)*interp m (x^2))
    (h' : p (x^2-2) m = (x^2-2)^(m%2)*interp m ((x^2-2)^2)) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 := by
  by_cases hs : m ≤ 256 ∧ (m%2=1 → m ≤ 65)
  · exact finite_exclude m hm hs.1 hs.2 x h h'
  · exact large_exclude m (by omega) (by omega) x h h'

/-- The diagonal two-trace lemma in every degree at least five. -/
theorem two_trace_all (m : ℕ) (hm : 5 ≤ m) (x : ℝ)
    (h : p x m = x^(m%2)*interp m (x^2))
    (h' : p (x^2-2) m = (x^2-2)^(m%2)*interp m ((x^2-2)^2)) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 ∨ (x^2 = 2 ∧ allowed m) := by
  by_cases hlo : m ≤ 16
  · exact two_trace_through_sixteen m hm hlo x h h'
  have := two_trace_high m (by omega) x h h'
  tauto

/-- Two matches imply agreement at all powers. The converse is immediate. -/
theorem two_iff_all (m : ℕ) (x : ℝ) :
    hit x m ∧ hit (c x 2) m ↔ ∀ r : ℤ, hit (c x r) m := by
  constructor
  · rintro ⟨h,h'⟩
    apply (diagonal_iff _ _).mpr
    by_cases h4 : m ≤ 4
    · exact Or.inl h4
    rw [c_two] at h'
    have hh := two_trace_all m (by omega) x h h'
    unfold admits ordinary
    tauto
  · exact fun h => ⟨by simpa using h 1, h 2⟩

theorem two_at_places {V : Type*} (x z : V → ℝ) (m : ℕ) (hm : 5 ≤ m) :
    m ∈ D x z ↔ ∀ᶠ v in cofinite, x v = z v →
      hit (x v) m ∧ hit (c (x v) 2) m := by
  simp only [D, Set.mem_setOf, hm, true_and, two_iff_all]

end Isolated
