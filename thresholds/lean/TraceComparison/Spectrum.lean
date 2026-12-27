import TraceComparison.Sign
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Real spectrum of the sign-field formulas

The order `n = 0` represents infinity. We convert the cross-product
statements to real densities, then compute the exact image of the sign-field
parameters below the cutoff. The existence statements refer to parameters
of the counting model, independently of any arithmetic realization.
-/

namespace TraceComparison.Sign

/-- Disagreement from inert agreement 1/4 and the conditional split count. -/
noncomputable def density (m n : ℕ) (linked : Bool) : ℝ :=
  3/4 - (num m n linked : ℝ) / den m n / 2

/-- We use field division at zero, so `family 0 = 11/16` is the limit term. -/
noncomputable def family (n : ℕ) : ℝ := 11/16 - 3 / (32 * (n : ℝ))

def spectrum (d : ℝ) : Prop :=
  (∃ n : ℕ, d = family n) ∨
  d = 9/16 ∨ d = 91/144 ∨ d = 193/288 ∨ d = 199/288 ∨
  d = 89/128 ∨ d = 403/576

theorem density_bound {m n : ℕ} {linked : Bool}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) :
    9/16 ≤ density m n linked := by
  have hp : 0 < (den m n : ℝ) := by exact_mod_cast den_pos hm n
  have h : 8 * (num m n linked : ℝ) ≤ 3 * den m n := by
    exact_mod_cast sharp (n := n) hm hl
  have hu : (num m n linked : ℝ) / den m n ≤ 3/8 :=
    (div_le_iff₀ hp).mpr (by linarith)
  unfold density
  linarith

theorem density_eq {m n : ℕ} {linked : Bool}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) :
    density m n linked = 9/16 ↔ linked = true ∧ m = 3 ∧ n = 1 := by
  have hp : 0 < (den m n : ℝ) := by exact_mod_cast den_pos hm n
  calc
    _ ↔ (num m n linked : ℝ) / den m n = 3/8 := by
      unfold density
      constructor <;> intro h <;> linarith
    _ ↔ 8 * (num m n linked : ℝ) = 3 * den m n := by
      rw [div_eq_iff hp.ne']
      constructor <;> intro h <;> linarith
    _ ↔ 8 * num m n linked = 3 * den m n := by norm_cast
    _ ↔ _ := equality hm hl

theorem density_ne {m n : ℕ} {linked : Bool}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) :
    density m n linked ≠ 7/10 := by
  have hp : 0 < (den m n : ℝ) := by exact_mod_cast den_pos hm n
  intro h
  unfold density at h
  have he : (num m n linked : ℝ) / den m n = 1/10 := by linarith
  rw [div_eq_iff hp.ne'] at he
  have hb : (den m n : ℝ) = 10 * (num m n linked : ℝ) := by linarith
  apply noEndpoint (n := n) hm hl
  exact_mod_cast hb

theorem density_le_iff {m n : ℕ} {linked : Bool}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) :
    density m n linked ≤ 7/10 ↔ rows m n linked := by
  have hp : 0 < (den m n : ℝ) := by exact_mod_cast den_pos hm n
  calc
    _ ↔ 1/10 ≤ (num m n linked : ℝ) / den m n := by
      unfold density
      constructor <;> intro h <;> linarith
    _ ↔ (den m n : ℝ) ≤ 10 * (num m n linked : ℝ) := by
      rw [le_div_iff₀ hp]
      constructor <;> intro h <;> linarith
    _ ↔ den m n ≤ 10 * num m n linked := by norm_cast
    _ ↔ _ := classification hm hl

theorem linked_six (n : ℕ) : density 6 n true = family n := by
  cases n with
  | zero => norm_num [density, family, num, den, A, B, mult, fin]
  | succ k =>
    norm_num [density, family, num, den, A, B, mult, fin]
    field_simp
    ring

theorem independent_two (n : ℕ) : density 2 n false = family (9 * n) := by
  cases n with
  | zero => norm_num [density, family, num, den, A, B, mult, fin]
  | succ k =>
    norm_num [density, family, num, den, A, B, mult, fin]
    field_simp
    ring

theorem spectrum_of_rows {m n : ℕ} {linked : Bool} (hr : rows m n linked) :
    spectrum (density m n linked) := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hn, hn'⟩ | ⟨rfl, rfl, hn, hn'⟩ |
    ⟨rfl, rfl, hn, hn'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hn, hn'⟩
  · exact Or.inl ⟨9 * n, independent_two n⟩
  · interval_cases n <;> norm_num [spectrum, density, num, den, A, B, mult, fin]
  · interval_cases n <;> norm_num [spectrum, density, num, den, A, B, mult, fin]
  · interval_cases n
    · norm_num [spectrum, density, num, den, A, B, mult, fin]
    · refine Or.inl ⟨3, ?_⟩
      norm_num [density, family, num, den, A, B, mult, fin]
    · refine Or.inl ⟨0, ?_⟩
      norm_num [density, family, num, den, A, B, mult, fin]
  · exact Or.inl ⟨n, linked_six n⟩
  · interval_cases n
    · refine Or.inl ⟨6, ?_⟩
      norm_num [density, family, num, den, A, B, mult, fin]
    · norm_num [spectrum, density, num, den, A, B, mult, fin]

/-- Every term has an explicit admissible parameter witness. In the converse
direction, the six rows exhaust even the unbounded search in `m` and `n`. -/
theorem spectrum_iff (d : ℝ) :
    spectrum d ↔ (d ≤ 7/10 ∧ ∃ (m n : ℕ) (linked : Bool),
      2 ≤ m ∧ (linked = true → 3 ∣ m) ∧ d = density m n linked) := by
  constructor
  · rintro (⟨n, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [← linked_six n]
      have h : rows 6 n true := by simp [rows]
      exact ⟨(density_le_iff (by decide) (by decide)).mpr h, 6, n, true,
        by decide, by decide, rfl⟩
    · refine ⟨by norm_num, 3, 1, true, by decide, by decide, ?_⟩
      norm_num [density, num, den, A, B, mult, fin]
    · refine ⟨by norm_num, 3, 1, false, by decide, by decide, ?_⟩
      norm_num [density, num, den, A, B, mult, fin]
    · refine ⟨by norm_num, 6, 1, false, by decide, by decide, ?_⟩
      norm_num [density, num, den, A, B, mult, fin]
    · refine ⟨by norm_num, 3, 2, false, by decide, by decide, ?_⟩
      norm_num [density, num, den, A, B, mult, fin]
    · refine ⟨by norm_num, 12, 2, true, by decide, by decide, ?_⟩
      norm_num [density, num, den, A, B, mult, fin]
    · refine ⟨by norm_num, 6, 2, false, by decide, by decide, ?_⟩
      norm_num [density, num, den, A, B, mult, fin]
  · rintro ⟨hd, m, n, linked, hm, hl, rfl⟩
    exact spectrum_of_rows ((density_le_iff hm hl).mp hd)

/-- Even the limit term is represented by finite order data, via the linked
order three row at determinant order three. -/
theorem finite_witness {d : ℝ} (hd : spectrum d) :
    ∃ (m n : ℕ) (linked : Bool), 2 ≤ m ∧ 1 ≤ n ∧ (linked = true → 3 ∣ m) ∧
      d = density m n linked := by
  obtain ⟨hb, m, n, linked, hm, hl, rfl⟩ := (spectrum_iff d).mp hd
  by_cases hn : 1 ≤ n
  · exact ⟨m, n, linked, hm, hn, hl, rfl⟩
  have hr := (density_le_iff hm hl).mp hb
  have hn' : n = 0 := by omega
  subst n
  refine ⟨3, 3, true, by decide, by decide, by decide, ?_⟩
  simp [rows] at hr
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [density, num, den, A, B, mult, fin]

private theorem family_bounds {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    family k ≤ family n ∧ family n ≤ 11/16 := by
  have h : (k : ℝ) ≤ n := by exact_mod_cast hn
  unfold family
  exact ⟨sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left h (by norm_num))) _, sub_le_self _ (by positivity)⟩

/-- None of the six extra terms belongs to the infinite family. -/
theorem family_separate (n : ℕ) :
    family n ≠ 9/16 ∧ family n ≠ 91/144 ∧ family n ≠ 193/288 ∧
    family n ≠ 199/288 ∧ family n ≠ 89/128 ∧ family n ≠ 403/576 := by
  by_cases hn : n ≤ 5
  · interval_cases n <;> norm_num [family]
  · have ⟨h₁, h₂⟩ := family_bounds (k := 6) (by decide) (by omega : 6 ≤ n)
    have h₃ : family 6 = 43/64 := by norm_num [family]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

/-- There are exactly four densities up to and including 41/64. -/
theorem first_four (d : ℝ) :
    spectrum d ∧ d ≤ 41/64 ↔ d = 9/16 ∨ d = 19/32 ∨ d = 91/144 ∨ d = 41/64 := by
  constructor
  · rintro ⟨(⟨n, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl), hd⟩
    · have h : n ≤ 2 := by
        by_contra hn
        have hb := (family_bounds (k := 3) (by decide) (by omega : 3 ≤ n)).1
        have h₃ : family 3 = 21/32 := by norm_num [family]
        linarith
      interval_cases n <;> revert hd <;> norm_num [family]
    all_goals revert hd
    all_goals norm_num
  · rintro (rfl | rfl | rfl | rfl)
    · norm_num [spectrum]
    · refine ⟨Or.inl ⟨1, ?_⟩, by norm_num⟩
      norm_num [family]
    · norm_num [spectrum]
    · refine ⟨Or.inl ⟨2, ?_⟩, by norm_num⟩
      norm_num [family]

end TraceComparison.Sign
