import Isolated.Local
import Isolated.Mixed
import Isolated.Bezout
import Mathlib.Order.Filter.Cofinite

/-!
# Cofinite comparison and the trichotomy

The place type is arbitrary. No density-one filter is used. D records
exact agreement of power traces with the candidate on the diagonal,
outside a finite exceptional set that may depend on the degree.
-/
noncomputable section
namespace Isolated
open Filter

abbrev E : Set ℕ := {8,9,10,16}
abbrev full : Set ℕ := {m | 5 ≤ m}

variable {V : Type*} (x z : V → ℝ)

def D : Set ℕ :=
  {m | 5 ≤ m ∧ ∀ᶠ v in cofinite, x v = z v → ∀ r : ℤ, hit (c (x v) r) m}

def Regular : Prop := ∀ᶠ v in cofinite, x v = z v → ordinary (x v)
def Restricted : Prop :=
  ∀ᶠ v in cofinite, x v = z v → ordinary (x v) ∨ (x v)^2 = 2

theorem D_iff (m : ℕ) : m ∈ D x z ↔
    5 ≤ m ∧ (Regular x z ∨ (Restricted x z ∧ m ∈ E)) := by
  have allowed_iff (hm : 5 ≤ m) : allowed m ↔ m ∈ E := by
    simp [E, allowed, show ¬m ≤ 4 by omega]
  constructor
  · rintro ⟨hm,h⟩
    refine ⟨hm, ?_⟩
    by_cases ha : allowed m
    · refine Or.inr ⟨?_,(allowed_iff hm).mp ha⟩
      filter_upwards [h] with v hv hdiag
      rcases (diagonal_iff _ _).mp (hv hdiag) with h'|h'|h'
      · omega
      · exact Or.inl h'
      · exact Or.inr h'.1
    · left
      filter_upwards [h] with v hv hdiag
      rcases (diagonal_iff _ _).mp (hv hdiag) with h'|h'|h'
      · omega
      · exact h'
      · exact (ha h'.2).elim
  · rintro ⟨hm,h⟩
    refine ⟨hm, ?_⟩
    rcases h with h | ⟨h,ha⟩
    · filter_upwards [h] with v hv hdiag
      exact (diagonal_iff _ _).mpr (Or.inr (Or.inl (hv hdiag)))
    · filter_upwards [h] with v hv hdiag
      apply (diagonal_iff _ _).mpr
      exact Or.inr ((hv hdiag).imp_right fun hh => ⟨hh,(allowed_iff hm).mpr ha⟩)

theorem regular_restricted (h : Regular x z) : Restricted x z := by
  filter_upwards [h] with v hv he
  exact Or.inl (hv he)

theorem exchange : D x z = D z x := by
  have inc (a b : V → ℝ) : D a b ⊆ D b a := by
    rintro m ⟨hm,h⟩
    refine ⟨hm, ?_⟩
    filter_upwards [h] with v hv he
    rw [he]; exact hv he.symm
  exact Set.Subset.antisymm (inc x z) (inc z x)

theorem trichotomy : D x z = D z x ∧
    (D x z = ∅ ∨ D x z = E ∨ D x z = full) := by
  refine ⟨exchange _ _, ?_⟩
  by_cases h : Regular x z
  · right; right
    ext m; simp [D_iff,full,h]
  by_cases h' : Restricted x z
  · right; left
    ext m
    simp [D_iff,h,h',E]; omega
  · left
    ext m; simp [D_iff,h,h']

theorem full_iff : D x z = full ↔ Regular x z := by
  constructor
  · intro h
    have hm : 5 ∈ D x z := by rw [h]; simp [full]
    simpa [D_iff,E] using hm
  · intro h
    ext m; simp [D_iff,full,h]

theorem middle_iff : D x z = E ↔ Restricted x z ∧
    {v | x v = z v ∧ (x v)^2 = 2}.Infinite := by
  have H : D x z = E ↔ Restricted x z ∧ ¬ Regular x z := by
    constructor
    · intro h
      have h8 : 8 ∈ D x z := by rw [h]; simp [E]
      have h5 : 5 ∉ D x z := by rw [h]; simp [E]
      simp [D_iff,E] at h8 h5
      exact ⟨h8.resolve_left h5, h5⟩
    · rintro ⟨ha,hb⟩
      ext m; simp [D_iff,ha,hb,E]; omega
  rw [H, ← frequently_cofinite_iff_infinite]
  refine and_congr_right fun h => ?_
  constructor
  · intro hn ha
    apply hn
    filter_upwards [h,ha] with v hv hv' he
    exact (hv he).resolve_right (fun h2 => hv' ⟨he,h2⟩)
  · intro hf hr
    apply hf
    filter_upwards [hr] with v hv
    rintro ⟨he,h2⟩
    rcases hv he with h0|h1|h4 <;> linarith

theorem empty_iff : D x z = ∅ ↔
    {v | x v = z v ∧ ¬ordinary (x v) ∧ (x v)^2 ≠ 2}.Infinite := by
  have H : D x z = ∅ ↔ ¬ Restricted x z := by
    constructor
    · intro h hr
      have hm : 8 ∈ D x z := (D_iff _ _ _).mpr ⟨by decide,Or.inr ⟨hr,by simp [E]⟩⟩
      simp [h] at hm
    · intro h
      have hr : ¬ Regular x z := fun a => h (regular_restricted x z a)
      ext m; simp [D_iff,hr,h]
  rw [H, ← frequently_cofinite_iff_infinite]
  unfold Restricted
  apply not_congr
  exact eventually_congr (Eventually.of_forall fun v => by tauto)

theorem forces_all {m : ℕ} (hm : m ∈ D x z) (h : m ∉ E) :
    D x z = full ∧ D z x = full := by
  rw [← exchange x z, and_self, full_iff]
  exact ((D_iff x z m).mp hm).2.resolve_right fun he => h he.2

/-- Componentwise admissibility of any common-parity sum, with a single
finite exceptional set for all its trace tests. -/
theorem sumCriterion {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (e : ℕ) (he : ∀ i ∈ s, d i%2 = e) :
    (∀ᶠ v in cofinite, x v = z v → shortTest s d (x v) e) ↔
      ∀ i ∈ s, d i ≤ 4 ∨ d i ∈ D x z := by
  constructor
  · intro h i hi
    by_cases h4 : d i ≤ 4
    · exact Or.inl h4
    refine Or.inr ⟨by omega, ?_⟩
    filter_upwards [h] with v hv hd
    exact all_powers ((finite_test s d he (x v)).mp (hv hd) i hi)
  · intro h
    have H : ∀ᶠ v in cofinite, ∀ i ∈ s, x v = z v → admits (x v) (d i) := by
      rw [eventually_all_finset]
      intro i hi
      rcases h i hi with hl|⟨_,ha⟩
      · exact Eventually.of_forall fun _ _ => Or.inl hl
      · filter_upwards [ha] with v hv hd
        exact (diagonal_iff _ _).mp (hv hd)
    filter_upwards [H] with v hv hd
    exact (finite_test s d he _).mpr fun i hi => hv i hi hd

/-- Finite power test for the diagonal restriction of a mixed product. -/
def mixed (i j : ℕ) := ∀ᶠ v in cofinite, x v = z v →
  ∀ r : ℤ, 1 ≤ r → r ≤ bound ((i+j)%2) →
    p (c (x v) r) i * p (c (x v) r) j =
      ∑ k ∈ Finset.range (min i j + 1), cand (c (x v) r) (i+j-2*k)

theorem mixedCriterion (i j : ℕ) : mixed x z i j ↔
    ∀ k ∈ Finset.range (min i j + 1), i+j-2*k ≤ 4 ∨ i+j-2*k ∈ D x z := by
  have he : ∀ k ∈ Finset.range (min i j + 1), (i+j-2*k)%2 = (i+j)%2 := by
    intro k hk; rw [Finset.mem_range] at hk; omega
  simpa only [mixed,mixed_sum,shortTest,sumHit] using
    sumCriterion x z _ (fun k => i+j-2*k) _ he

theorem middle_mixed (h : D x z = E) (i j : ℕ) (hi : 0 < i)
    (hj : 0 < j) (ht : 5 ≤ i+j) :
    mixed x z i j ↔ (i = 1 ∧ j = 9) ∨ (i = 9 ∧ j = 1) := by
  rw [mixedCriterion, h]
  simpa only [allowed,E,Set.mem_insert_iff,Set.mem_singleton_iff] using
    mixed_allowed i j hi hj ht

theorem two_through_sixteen (m : ℕ) (hlo : 5 ≤ m) (hhi : m ≤ 16) :
    m ∈ D x z ↔ ∀ᶠ v in cofinite, x v = z v →
      hit (x v) m ∧ hit (c (x v) 2) m := by
  constructor
  · rintro ⟨_,h⟩
    filter_upwards [h] with v hv hd
    exact ⟨by simpa using hv hd 1,hv hd 2⟩
  · intro h
    refine ⟨hlo, ?_⟩
    filter_upwards [h] with v hv hd
    obtain ⟨h1,h2⟩ := hv hd
    rw [c_two] at h2
    apply (diagonal_iff _ _).mpr
    have ht := two_trace_through_sixteen m hlo hhi (x v) h1 h2
    unfold admits ordinary
    tauto

end Isolated
