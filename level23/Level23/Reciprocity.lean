module
public import Level23.CubeTest

/-! A precise remaining problem using only two binary forms and a cube
in a quadratic algebra over the residue field. -/
@[expose] public section
namespace Level23
variable {p : ℕ} [hp : Fact p.Prime]

def FormLaw (p : ℕ) [Fact p.Prime] : Prop :=
  (∀ x y : ℤ, x^2+x*y+6*y^2 = (p:ℤ) → Test p (2*x+y) y) ∧
  (∀ x y : ℤ, 2*x^2+x*y+3*y^2 = (p:ℤ) → ¬ Test p (4*x+y) y)

theorem form_law_iff (hp3 : 3 < p) (hn : p ≠ 23) :
    e p = (rootCount p : ℤ)-1 ↔ FormLaw p := by
  have nz (n : ℕ) (h : n.Prime) (hne : p ≠ n) : (n : ZMod p) ≠ 0 :=
    fun h0 ↦ hne ((Nat.prime_dvd_prime_iff_eq hp.out h).mp ((ZMod.natCast_eq_zero_iff n p).mp h0))
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using nz 2 (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using nz 3 (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6:ZMod p)=2*3 by ring]
    exact mul_ne_zero h2 h3
  have h23 : (23 : ZMod p) ≠ 0 := by simpa using nz 23 (by decide) hn
  have first (x y : ℤ) (h : x^2+x*y+6*y^2 = (p:ℤ)) :
      HasRoot p ↔ Test p (2*x+y) y := by
    simpa using form_test h6 h23 1 6 x y (by decide) (by simpa)
  have second (x y : ℤ) (h : 2*x^2+x*y+3*y^2 = (p:ℤ)) :
      HasRoot p ↔ Test p (4*x+y) y := by
    convert form_test h6 h23 2 3 x y (by decide) h using 2
    ring
  by_cases hs : IsSquare (-23 : ZMod p)
  · rw [split_comparison_iff hn hs]
    constructor
    · intro he
      constructor
      · exact fun x y h ↦ (first x y h).mp (he.mpr ⟨x,y,h⟩)
      · intro x y h ht
        obtain ⟨u,v,huv⟩ := he.mp ((second x y h).mpr ht)
        exact Rays.disjoint huv h
    · intro law
      constructor
      · intro hr
        rcases represents_of_square p hs with ha|⟨x,y,hb⟩
        · exact ha
        · exact (law.2 x y hb ((second x y hb).mp hr)).elim
      · rintro ⟨x,y,h⟩
        exact (first x y h).mpr (law.1 x y h)
  · refine ⟨fun _ ↦ ⟨?_,?_⟩,fun _ ↦ inert_correspondence hs⟩
    · intro x y h
      exact (no_form hs 1 6 x y (by decide) (by decide) (by simpa)).elim
    · intro x y h
      exact (no_form hs 2 3 x y (by decide) (by decide) h).elim

theorem reciprocity_iff :
    (∀ (p : ℕ) [Fact p.Prime], e p = (rootCount p : ℤ)-1) ↔
    ∀ (p : ℕ) [Fact p.Prime], 3 < p → p ≠ 23 → FormLaw p := by
  constructor
  · intro h p _ hp3 hn
    exact (form_law_iff hp3 hn).mp (h p)
  · intro h p hp
    by_cases hn : p ≠ 23
    · by_cases hp3 : 3 < p
      · exact (form_law_iff hp3 hn).mpr (h p hp3 hn)
      · have := hp.out.two_le
        exact sample p (by omega)
    · exact sample p (by omega)
end Level23
