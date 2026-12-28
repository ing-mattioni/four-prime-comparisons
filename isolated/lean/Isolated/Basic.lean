import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Symmetric traces for determinant-one parameters and diagonal interpolation. -/
noncomputable section
namespace Isolated

/-- Trace of the symmetric power, in the normalization of §4. -/
def p (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => x * p x (n+1) - p x n

/-- After taking out the parity factor, match the traces at 0,1,2
(even) or 1,2 (odd). The variable t is the squared trace. -/
def interp (m : ℕ) (t : ℝ) : ℝ :=
  if m % 2 = 0 then
    (t-1)*(t-4)/4*p 0 m + t*(4-t)/3*p 1 m + t*(t-1)/12*((m:ℝ)+1)
  else (4-t)/3*p 1 m + (t-1)/6*((m:ℝ)+1)

/-- The degrees admitted at a diagonal place of projective order four. -/
def allowed (m : ℕ) : Prop := m ≤ 4 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 16

end Isolated
