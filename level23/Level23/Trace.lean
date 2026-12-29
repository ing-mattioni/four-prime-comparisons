module
public import Level23.Counts
public import Level23.SplitRoots

/-!
Prime coefficients of η(z)η(23z) and roots of X³ − X − 1.

The comparison is unconditional at nonsquare primes and at 23. At the
other primes the exact missing assertion is the classical cubic splitting
criterion for the principal form of discriminant −23.
-/
@[expose] public section
open OMA.P_mo_398280_R1_H4
namespace Level23

variable {p : ℕ} [hp : Fact p.Prime]

def Principal (p : ℕ) : Prop := ∃ x y : ℤ, x^2+x*y+6*y^2 = (p:ℤ)

def HasRoot (p : ℕ) [Fact p.Prime] : Prop := ∃ x : ZMod p, x^3-x-1=0

theorem integral_coeff (n : ℕ) : 2*e n = (r1 n : ℤ) - r2 n := by
  have hh := theta_eta_coeff n
  unfold b at hh
  have : 2*(e n : ℂ) = (r1 n : ℂ) - r2 n := by linear_combination -2*hh
  exact_mod_cast this

theorem e_principal (hn : p ≠ 23) (h : Principal p) : e p = 2 := by
  obtain ⟨x,y,h⟩ := h
  obtain ⟨h1,h2⟩ := principal_counts h hn
  have := integral_coeff p
  omega

theorem e_secondary {x y : ℤ} (h : 2*x^2+x*y+3*y^2 = (p:ℤ)) : e p = -1 := by
  obtain ⟨h1,h2⟩ := secondary_counts h
  have := integral_coeff p
  omega

instance factPrime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem ramified : e 23 = 1 ∧ rootCount 23 = 2 := by
  obtain ⟨h1,h2⟩ := ramified_counts
  have := integral_coeff 23
  refine ⟨by omega,?_⟩
  apply Finset.card_eq_two.mpr
  refine ⟨3,10,by decide,?_⟩
  apply Finset.ext
  decide

theorem split_coeff (hn : p ≠ 23) (hs : IsSquare (-23 : ZMod p)) :
    (Principal p ∧ e p = 2) ∨ (¬Principal p ∧ e p = -1) := by
  rcases represents_of_square p hs with ha|⟨x,y,hb⟩
  · exact Or.inl ⟨ha,e_principal hn ha⟩
  · refine Or.inr ⟨?_,e_secondary hb⟩
    rintro ⟨u,v,huv⟩
    exact Rays.disjoint huv hb

/-- An unconditional comparison at every prime, including the ramified prime. -/
theorem error_trichotomy :
    e p - ((rootCount p : ℤ)-1) = 0 ∨ e p - ((rootCount p : ℤ)-1) = 3 ∨
    e p - ((rootCount p : ℤ)-1) = -3 := by
  by_cases hn : p = 23
  · subst p
    have := ramified
    omega
  by_cases hs : IsSquare (-23 : ZMod p)
  · have hr := split_rootCount hn hs
    have := split_coeff hn hs
    omega
  · rw [inert_correspondence hs]
    simp

theorem mod_three : (e p : ZMod 3) = (rootCount p : ZMod 3) - 1 := by
  suffices hh : (3:ℤ) ∣ e p - ((rootCount p : ℤ)-1) by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hh
    simpa [sub_eq_zero] using h
  rcases error_trichotomy (p := p) with h|h|h <;> rw [h] <;> norm_num

theorem split_comparison_iff (hn : p ≠ 23) (hs : IsSquare (-23 : ZMod p)) :
    e p = (rootCount p : ℤ)-1 ↔ (HasRoot p ↔ Principal p) := by
  unfold HasRoot
  rw [← split_three_iff hn hs]
  have hr := split_rootCount hn hs
  rcases split_coeff hn hs with ⟨ha,hc⟩|⟨ha,hc⟩ <;> simp [ha] <;> omega

/-- The arithmetic input that remains. It is a proposition, never an axiom. -/
def SplittingCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 23 →
  IsSquare (-23 : ZMod p) → (HasRoot p ↔ Principal p)

theorem comparison_iff :
    (∀ (p : ℕ) [Fact p.Prime], e p = (rootCount p : ℤ)-1) ↔ SplittingCriterion := by
  constructor
  · intro h p _ hn hs
    exact (split_comparison_iff hn hs).mp (h p)
  · intro h p _
    by_cases hn : p = 23
    · subst p
      have := ramified
      omega
    by_cases hs : IsSquare (-23 : ZMod p)
    · exact (split_comparison_iff hn hs).mpr (h p hn hs)
    exact inert_correspondence hs

end Level23
