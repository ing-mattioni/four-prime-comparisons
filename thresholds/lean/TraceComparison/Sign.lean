import Std

/-!
# Sign-field arithmetic for the mixed trace comparison

We start with the sign-field counting formula. A finite rotation order is
`m ≥ 2`. The cubic relation is independent (`false`) or linked (`true`).
The latter requires `3 ∣ m`. We encode an infinite determinant order by
`n = 0`, so that `fin n / mult n` stands for the reciprocal, including zero.

At unit phase, the conditional split agreement is `q = num / den`.
Since the disagreement is `3/4 - q/2`, the cutoff `7/10` is equivalent to
`den ≤ 10 * num`. All proofs work with integer cross-products.
-/

namespace TraceComparison.Sign

/-- Constant coefficient of the sign-field formula, scaled by `24 * m`. -/
def A (m : Nat) (linked : Bool) : Nat :=
  if 2 ∣ m then (if linked then 18 else 6) else 0

/-- Phase coefficient of the sign-field formula, scaled by `24 * m`. -/
def B (m : Nat) (linked : Bool) : Nat :=
  if linked then (if 9 ∣ m then 3 else 27) else (if 3 ∣ m then 17 else 1)

def mult (n : Nat) : Nat := if n = 0 then 1 else n
def fin (n : Nat) : Nat := if n = 0 then 0 else 1

def num (m n : Nat) (linked : Bool) : Nat :=
  A m linked * mult n + B m linked * fin n

def den (m n : Nat) : Nat := 24 * m * mult n

/-- The six alternatives surviving the agreement cutoff. -/
def rows (m n : Nat) (linked : Bool) : Prop :=
  (linked = false ∧ m = 2) ∨
  (linked = false ∧ m = 3 ∧ 1 ≤ n ∧ n ≤ 2) ∨
  (linked = false ∧ m = 6 ∧ 1 ≤ n ∧ n ≤ 2) ∨
  (linked = true ∧ m = 3 ∧ 1 ≤ n ∧ n ≤ 3) ∨
  (linked = true ∧ m = 6) ∨
  (linked = true ∧ m = 12 ∧ 1 ≤ n ∧ n ≤ 2)

theorem mult_pos (n : Nat) : 0 < mult n := by
  unfold mult
  split <;> omega

theorem den_pos {m : Nat} (hm : 2 ≤ m) (n : Nat) : 0 < den m n :=
  Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (mult_pos n)

theorem fin_le_mult (n : Nat) : fin n ≤ mult n := by
  unfold fin mult
  split <;> omega

private def candidate (m : Nat) (linked : Bool) : Prop :=
  (linked = false ∧ m = 2) ∨ (linked = false ∧ m = 3) ∨ (linked = false ∧ m = 6) ∨
  (linked = true ∧ m = 3) ∨ (linked = true ∧ m = 6) ∨ (linked = true ∧ m = 12)

/-- Maximizing the phase contribution reduces the unbounded search to six pairs. -/
private theorem restrictOrder {m n : Nat} {linked : Bool}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) (h : den m n ≤ 10 * num m n linked) :
    candidate m linked := by
  have hnum : num m n linked ≤ (A m linked + B m linked) * mult n := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (fin_le_mult n)) _
  have bound : 24 * m ≤ 10 * (A m linked + B m linked) := by
    apply Nat.le_of_mul_le_mul_right _ (mult_pos n)
    rw [Nat.mul_assoc 10]
    exact Nat.le_trans h (Nat.mul_le_mul_left _ hnum)
  cases linked <;> simp [candidate, A, B] at bound hl ⊢ <;>
    split at bound <;> split at bound <;> omega

private theorem evaluateRows {m n : Nat} {linked : Bool} (hc : candidate m linked) :
    (den m n ≤ 10 * num m n linked → rows m n linked) ∧
    (rows m n linked → den m n < 10 * num m n linked) ∧
    (8 * num m n linked ≤ 3 * den m n) ∧
    (8 * num m n linked = 3 * den m n ↔ linked = true ∧ m = 3 ∧ n = 1) := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    cases n <;> simp [den, num, A, B, mult, fin, rows] <;> omega

theorem strictOfRows {m n : Nat} {linked : Bool} (hr : rows m n linked) :
    den m n < 10 * num m n linked := by
  have hc : candidate m linked := by
    cases linked <;> simp [rows, candidate] at hr ⊢ <;> omega
  exact (evaluateRows hc).2.1 hr

theorem classification {m n : Nat} {linked : Bool}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) :
    den m n ≤ 10 * num m n linked ↔ rows m n linked :=
  ⟨fun h => (evaluateRows (restrictOrder hm hl h)).1 h, fun hr => Nat.le_of_lt (strictOfRows hr)⟩

theorem noEndpoint {m n : Nat} {linked : Bool}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) :
    den m n ≠ 10 * num m n linked := by
  intro h
  have := strictOfRows ((classification hm hl).mp (Nat.le_of_eq h))
  omega

theorem sharp {m n : Nat} {linked : Bool}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) :
    8 * num m n linked ≤ 3 * den m n := by
  by_cases h : den m n ≤ 10 * num m n linked
  · exact (evaluateRows (n := n) (restrictOrder hm hl h)).2.2.1
  · omega

theorem equality {m n : Nat} {linked : Bool}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) :
    8 * num m n linked = 3 * den m n ↔ linked = true ∧ m = 3 ∧ n = 1 := by
  constructor
  · intro h
    have hc := restrictOrder (n := n) hm hl (by omega)
    exact (evaluateRows hc).2.2.2.mp h
  · rintro ⟨rfl, rfl, rfl⟩
    decide


/-- The gap immediately below the extremal split agreement. -/
theorem secondSharp {m n : Nat} {linked : Bool}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m)
    (hne : ¬ (linked = true ∧ m = 3 ∧ n = 1)) :
    16 * num m n linked ≤ 5 * den m n ∧
    (16 * num m n linked = 5 * den m n ↔ linked = true ∧ m = 6 ∧ n = 1) := by
  by_cases h : den m n ≤ 10 * num m n linked
  · rcases restrictOrder hm hl h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      cases n <;> simp [den, num, A, B, mult, fin] at hne ⊢ <;> omega
  · refine ⟨by omega, fun _ => by omega, ?_⟩
    rintro ⟨rfl, rfl, rfl⟩
    decide

/-- Two endpoint estimates for rotated comparison at phase weights 0 and 1/2.
The second endpoint has a unique maximizing pair of rotation data. -/
theorem endpoints {m : Nat} {linked : Bool}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) :
    A m linked ≤ 3 * m ∧ 4 * A m linked + 2 * B m linked ≤ 21 * m ∧
    (A m linked = 3 * m ↔ (linked = false ∧ m = 2) ∨ (linked = true ∧ m = 6)) ∧
    (4 * A m linked + 2 * B m linked = 21 * m ↔ linked = true ∧ m = 6) := by
  cases linked <;> simp [A, B] at hl ⊢ <;> split <;> split <;> omega

/-- For every rational phase weight `u = e / r` in [0,1/2], the agreement
is at most `1/8 + 3u/16`. Interpolate the endpoints with weights r−2e and e. -/
theorem rotated {m e r : Nat} {linked : Bool}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) (he : 2 * e ≤ r) :
    2 * (A m linked * r + B m linked * e) ≤ 6 * m * r + 9 * m * e := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le he
  have h₀ := Nat.mul_le_mul_right w (endpoints hm hl).1
  have h₁ := Nat.mul_le_mul_right e (endpoints hm hl).2.1
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm _ 2] at h₀ h₁ ⊢
  omega


/-- For positive phase weights up to 1/2, only the linked order six
row attains the rotated bound. At zero weight, order two also attains it. -/
theorem rotatedEquality {m e r : Nat} {linked : Bool}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) (hr : 0 < r) (he : 2 * e ≤ r) :
    2 * (A m linked * r + B m linked * e) = 6 * m * r + 9 * m * e ↔
      (linked = true ∧ m = 6) ∨ (e = 0 ∧ linked = false ∧ m = 2) := by
  obtain ⟨h₀, h₁, heq₀, heq₁⟩ := endpoints hm hl
  constructor
  · intro h
    by_cases hz : e = 0
    · subst e
      have ha : A m linked = 3 * m := by
        apply Nat.eq_of_mul_eq_mul_right hr
        simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_assoc] at h ⊢
        omega
      exact (heq₀.mp ha).elim (fun h' => Or.inr ⟨rfl, h'⟩) Or.inl
    · left
      apply heq₁.mp
      apply Nat.le_antisymm h₁
      obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le he
      have hzero := Nat.mul_le_mul_right w h₀
      apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm _ 2] at hzero h ⊢
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      simp [A, B] <;> omega

end TraceComparison.Sign
