module
public import Level23.PSEuler
public import Level23.ArtinConductor
public import Level23.PSCells

/-! Conductors of the two inducing characters and comparison with
the Artin exponent at each finite prime, for either ordering. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.Adelic.Principal
noncomputable section

local instance instPrimePSConductor (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

variable {v : Place}

/-- Trivial on the units congruent to 1 modulo the n-th power of p.
Level zero means triviality on all units. -/
def trivialAt (χ : (localRing v)ˣ →* ℂ) (n : ℕ) : Prop :=
  ∀ t : (localRing v)ˣ, ‖t.val‖ = 1 → ‖t.val - 1‖ ≤ ‖(uniformizer v).val‖^n → χ t = 1

def HasExponent (χ : (localRing v)ˣ →* ℂ) (n : ℕ) : Prop :=
  IsLeast {k | trivialAt χ k} n

theorem exponent_zero (χ : (localRing v)ˣ →* ℂ) :
    HasExponent χ 0 ↔ trivialOnUnits χ := by
  constructor
  · intro h t ht
    apply h.1 t ht
    rw [pow_zero,sub_eq_add_neg]
    exact (Padic.nonarchimedean _ _).trans (max_le ht.le (by simp))
  intro h
  exact ⟨fun t ht _ => h t ht,fun n _ => Nat.zero_le n⟩

namespace Param

theorem bad_exponent (Q : Param place23) : HasExponent Q.second 1 := by
  constructor
  · intro t _ ht
    rw [pow_one] at ht
    apply Q.second_small
    refine lt_of_le_of_lt ht ?_
    rw [uniformizer_val,show (prime place23 : localRing place23) = 23 by exact_mod_cast prime23]
    exact small23
  intro n hn
  by_contra! h
  obtain rfl : n = 0 := by omega
  exact Q.ramified_conductor.2 ((exponent_zero _).mp ⟨hn,fun k _ => Nat.zero_le k⟩)

variable (P : Param v)

theorem conductor_exponents (swapped : Bool) :
    ∃ i j : ℕ, HasExponent (P.ordered swapped).1 i ∧ HasExponent (P.ordered swapped).2 j ∧
      i + j = if v = place23 then 1 else 0 := by
  have ha := (exponent_zero P.first).mpr P.first_unit
  have hb : HasExponent P.second (if v = place23 then 1 else 0) := by
    split
    · subst v
      exact P.bad_exponent
    · rename_i h
      exact (exponent_zero _).mpr (P.second_unit h)
  cases swapped
  · exact ⟨_,_,ha,hb,zero_add _⟩
  exact ⟨_,_,hb,ha,add_zero _⟩

theorem conductor_artin (swapped : Bool) (Q : Ideal (𝓞 Artin.K)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(prime v : ℤ)})] :
    ∃ i j : ℕ, HasExponent (P.ordered swapped).1 i ∧ HasExponent (P.ordered swapped).2 j ∧
      Artin.artinExponent Artin.rho Q = ((i + j : ℕ) : ℚ) := by
  obtain ⟨i,j,hi,hj,he⟩ := P.conductor_exponents swapped
  refine ⟨i,j,hi,hj,?_⟩
  rw [Artin.artin_exponent (prime v) Q,he]
  by_cases hv : v = place23
  · simp [hv,prime23]
  have hn : prime v ≠ 23 := by
    intro h
    apply hv
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    exact Subtype.ext (h.trans prime23.symm)
  simp [hv,hn]

end Param
end
end Level23.Adelic.Principal
