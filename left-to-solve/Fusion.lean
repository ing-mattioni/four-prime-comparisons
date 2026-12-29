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
end

/-!
# Integral candidate multiplicities for all symmetric powers

Use the affine E₈ McKay graph in the order 1, D, A, C, U, M, B, D′, A′.
The two initial vectors and the graph recurrence determine all rows.
After 60 steps the increment is the corresponding parity part of the
regular character. The finite base cases are checked by the kernel.
-/

namespace Isolated.Fusion

/-- Coordinates in the order 1, D, A, C, U, M, B, D′, A′. -/
@[ext] structure Vec where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ
  v6 : ℤ
  v7 : ℤ
  v8 : ℤ
  deriving DecidableEq

def sumVec (a b : Vec) : Vec := ⟨a.v0+b.v0, a.v1+b.v1, a.v2+b.v2, a.v3+b.v3, a.v4+b.v4,
    a.v5+b.v5, a.v6+b.v6, a.v7+b.v7, a.v8+b.v8⟩

def diffVec (a b : Vec) : Vec := ⟨a.v0-b.v0, a.v1-b.v1, a.v2-b.v2, a.v3-b.v3, a.v4-b.v4,
    a.v5-b.v5, a.v6-b.v6, a.v7-b.v7, a.v8-b.v8⟩

instance : Add Vec := ⟨sumVec⟩
instance : Sub Vec := ⟨diffVec⟩

private theorem add_eq (a b : Vec) : a+b = sumVec a b := rfl
private theorem sub_eq (a b : Vec) : a-b = diffVec a b := rfl

/-- Multiply by the first degree-two character according to the graph. -/
def step (w : Vec) : Vec :=
  ⟨w.v1, w.v0+w.v2, w.v1+w.v3, w.v2+w.v4, w.v3+w.v5, w.v4+w.v6+w.v8,
    w.v5+w.v7, w.v6, w.v5⟩

/-- Candidate for the m-th symmetric power. -/
def v : ℕ → Vec
  | 0 => ⟨1,0,0,0,0,0,0,0,0⟩
  | 1 => ⟨0,1,0,0,0,0,0,0,0⟩
  | m+2 => step (v (m+1)) - v m

theorem recurrence (m : ℕ) : v (m+2) = step (v (m+1)) - v m := by rw [v]

/-- Evaluation on a pair of normalized real traces. -/
noncomputable def characterValue (w : Vec) (x z : ℝ) : ℝ :=
  w.v0 + w.v1*x + w.v2*(x^2-1) + w.v3*(x*(x^2-2)) + w.v4*(x^4-3*x^2+1) +
  w.v5*(x*(z^2-1)) + w.v6*(x*z) + w.v7*z + w.v8*(z^2-1)

/-- The regular increment of the specified parity. -/
def reg (m : ℕ) : Vec :=
  if m%2=0 then ⟨1,0,3,0,5,0,4,0,3⟩ else ⟨0,2,0,4,0,6,0,2,0⟩

def Vec.Nonneg (w : Vec) : Prop :=
  0 ≤ w.v0 ∧ 0 ≤ w.v1 ∧ 0 ≤ w.v2 ∧ 0 ≤ w.v3 ∧ 0 ≤ w.v4 ∧
  0 ≤ w.v5 ∧ 0 ≤ w.v6 ∧ 0 ≤ w.v7 ∧ 0 ≤ w.v8

instance (w : Vec) : Decidable w.Nonneg := by unfold Vec.Nonneg; infer_instance

set_option maxHeartbeats 800000 in
private theorem v60 : v 60 = v 0 + reg 0 := by decide +kernel

set_option maxHeartbeats 800000 in
private theorem v61 : v 61 = v 1 + reg 1 := by decide +kernel

set_option maxHeartbeats 800000 in
private theorem small : ∀ i : Fin 60, (v i.val).Nonneg := by decide +kernel

private theorem reg_step (m : ℕ) : step (reg (m+1)) - reg m = reg (m+2) := by
  rcases (show m%2 = 0 ∨ m%2 = 1 by omega) with h|h
  · simp only [reg, h, show (m+1)%2 = 1 by omega, show (m+2)%2 = 0 by omega]
    decide
  · simp only [reg, h, show (m+1)%2 = 0 by omega, show (m+2)%2 = 1 by omega]
    decide

private theorem combine (a b c d : Vec) :
    step (a+b) - (c+d) = (step a - c) + (step b - d) := by
  ext <;> simp [step, add_eq, sub_eq, sumVec, diffVec] <;> ring

/-- All 60-step increments are regular. -/
theorem periodic (m : ℕ) : v (m+60) = v m + reg m := by
  induction m using Nat.twoStepInduction with
  | zero => exact v60
  | one => exact v61
  | more m hm hm1 =>
    rw [show m+2+60 = m+60+2 by omega, recurrence,
      show m+60+1 = m+1+60 by omega, hm1, hm, combine, reg_step, ← recurrence]

private theorem add_nonneg {a b : Vec} (ha : a.Nonneg) (hb : b.Nonneg) :
    (a+b).Nonneg := by
  simp [Vec.Nonneg, add_eq, sumVec] at ha hb ⊢
  omega

theorem nonneg (m : ℕ) : (v m).Nonneg := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 60
    · exact small ⟨m,h⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k+60 := ⟨m-60, by omega⟩
    rw [periodic]
    apply add_nonneg (ih k (by omega))
    unfold reg
    split <;> decide

/-- The central sign of every constituent is the parity of the power. -/
theorem parity (m : ℕ) :
    (m%2 = 0 → (v m).v1=0 ∧ (v m).v3=0 ∧ (v m).v5=0 ∧ (v m).v7=0) ∧
    (m%2 = 1 → (v m).v0=0 ∧ (v m).v2=0 ∧ (v m).v4=0 ∧ (v m).v6=0 ∧ (v m).v8=0) := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m hm hm1 =>
    rw [recurrence]
    rcases (show m%2 = 0 ∨ m%2 = 1 by omega) with h|h
    · simp [h, show (m+1)%2 = 1 by omega, show (m+2)%2 = 0 by omega] at hm hm1 ⊢
      simp [step, sub_eq, diffVec, hm, hm1]
    · simp [h, show (m+1)%2 = 0 by omega, show (m+2)%2 = 1 by omega] at hm hm1 ⊢
      simp [step, sub_eq, diffVec, hm, hm1]


theorem eval_sub (a b : Vec) (x z : ℝ) :
    characterValue (a-b) x z = characterValue a x z - characterValue b x z := by
  rw [sub_eq]
  simp only [characterValue, diffVec, Int.cast_sub]
  ring

/-- Only three coordinates require a relation on x and z. -/
private theorem defect (a : Vec) (x z : ℝ) :
    characterValue (step a) x z - x * characterValue a x z =
    a.v4 * (x*(z^2+4*x^2-4-x^4)) +
    a.v5 * (x^4-2*x^2+x*z+z^2-x^2*z^2) +
    a.v6 * ((z-x)*(x*z+1)) := by
  simp only [characterValue, step, Int.cast_add]
  ring

theorem eval_step (w : Vec) (x z : ℝ)
    (h : (x=z ∧ (x^2=0 ∨ x^2=1 ∨ x^2=4)) ∨ (x*z = -1 ∧ x^2+z^2=3)) :
    characterValue (step w) x z = x * characterValue w x z := by
  apply sub_eq_zero.mp
  rw [defect]
  rcases h with ⟨rfl, h⟩ | ⟨h₁,h₂⟩
  · have hh : x * (x^2-1)*(x^2-4) = 0 := by
      rcases h with h | h | h
      · rw [show x=0 by nlinarith]; ring
      · rw [h]; ring
      · rw [h]; ring
    linear_combination -(w.v4:ℝ) * hh
  · have hh : x^4-3*x^2+1 = 0 := by
      linear_combination x^2 * h₂ - (x*z-1) * h₁
    have e₄ : x*(z^2+4*x^2-4-x^4) = 0 := by
      linear_combination x * h₂ - x * hh
    have e₅ : x^4-2*x^2+x*z+z^2-x^2*z^2 = 0 := by
      linear_combination hh + h₂ + (2-x*z) * h₁
    rw [e₄, e₅, h₁]
    ring

/-- The integral candidates have exactly the desired character at all
nine binary icosahedral trace pairs. -/
theorem table (m : ℕ) (x z : ℝ)
    (h : (x=z ∧ (x^2=0 ∨ x^2=1 ∨ x^2=4)) ∨ (x*z = -1 ∧ x^2+z^2=3)) :
    characterValue (v m) x z = p x m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [characterValue, v, p]
  | one => simp [characterValue, v, p]
  | more m hm hm1 => rw [recurrence, eval_sub, eval_step _ _ _ h, hm, hm1, p]

/-- The value at the identity gives the exact total dimension. -/
theorem rank_eq (m : ℕ) : characterValue (v m) 2 2 = (m:ℝ)+1 := by
  rw [table m 2 2 (by left; norm_num)]
  induction m using Nat.twoStepInduction with
  | zero => norm_num [p]
  | one => norm_num [p]
  | more m hm hm1 => rw [p, hm1, hm]; push_cast; ring

/-- At every diagonal input, evaluation of the candidate is precisely
the interpolant, whether or not the point lies in the finite table. -/
theorem diagonal (m : ℕ) (x : ℝ) :
    characterValue (v m) x x = x^(m%2) * interp m (x^2) := by
  unfold interp
  rw [← table m 0 0 (by left; norm_num), ← table m 1 1 (by left; norm_num), ← rank_eq]
  rcases (show m%2=0 ∨ m%2=1 by omega) with h|h
  · have hh := (parity m).1 h
    simp [characterValue, hh, h]
    ring
  · have hh := (parity m).2 h
    simp [characterValue, hh, h]
    ring

end Isolated.Fusion
