import Isolated.FiniteSound
import Isolated.FiniteOdd
import Isolated.FiniteEvenA
import Isolated.FiniteEvenB
import Isolated.FiniteEvenC

/-!
# Exact finite exclusion in the two-coefficient test

Put t = x². The first trace gives F(t) = 0 away from x = 0, with
F = 12(Q − I). The two equalities together give G(t) = 0, with
G = 12⁴ · auxTwo. The supplied witnesses check one identity per degree

  A(t) F(t) + B(t) G(t) = n · (t(t−1)(t−4))²

for a positive integer n. The identity follows from a single exact
evaluation at a sufficiently large power of two, combined with a bound
on both unsigned contributions at 1. See FiniteBase and FiniteSound.
-/
namespace Isolated
open FiniteCert

theorem finite_exclude (m : ℕ) (hlo : 17 ≤ m) (hhi : m ≤ 256)
    (hod : m%2 = 1 → m ≤ 65) (x : ℝ)
    (h : p x m = x^(m%2)*interp m (x^2))
    (h' : p (x^2-2) m = (x^2-2)^(m%2)*interp m ((x^2-2)^2)) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 := by
  obtain ⟨w,ok⟩ : ∃ w, test m w = true := by
    by_cases he : m%2 = 1
    · rw [show m = 2*(m/2)+1 by omega]
      exact coversOdd _ (by omega) (by omega)
    rw [show m = 2*(m/2)+0 by omega]
    by_cases h1 : m/2 ≤ 68
    · exact coversEvenA _ (by omega) h1
    by_cases h2 : m/2 ≤ 101
    · exact coversEvenB _ (by omega) h2
    exact coversEvenC _ (by omega) (by omega)
  exact sound m w ok x h h'

end Isolated
