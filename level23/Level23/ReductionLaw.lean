module
public import Level23.Normalize

@[expose] public section
namespace Level23
open Normalize

theorem at101 : e 101 = 2 := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  exact e_principal (p:=101) (by decide) ⟨1,4,by norm_num⟩

theorem via_reduced_law
    (law : ∀ (p : ℕ) [Fact p.Prime], 3 < p → p ≠ 23 → p ≠ 101 → ReducedLaw p) :
    ∀ (p : ℕ) [Fact p.Prime], e p = (rootCount p : ℤ)-1 := by
  intro p hp
  by_cases h101 : p = 101
  · subst p
    have hs : IsSquare (-23 : ZMod 101) := ⟨49,by decide +revert⟩
    rw [at101, (split_three_iff (by decide) hs).mpr ⟨20,by decide +revert⟩]
    norm_num
  by_cases hp3 : 3 < p
  case neg =>
    have := hp.out.two_le
    exact sample p (by omega)
  by_cases hn : p ≠ 23
  case neg => exact sample p (by omega)
  by_cases hs : IsSquare (-23 : ZMod p)
  case neg => exact inert_correspondence hs
  rw [split_comparison_iff hn hs]
  have h (k X Y : ℤ) (hk : k=1 ∨ (k=8 ∧ Odd X ∧ Odd Y))
      (he : X^2+23*Y^2=k*p) : HasRoot p ↔ k=1 := by
    obtain ⟨m,U,V,hg⟩ := move hp3 h101 hk he
    exact (good_test hp3 hn h101 hg).trans (law p hp3 hn h101 k m U V hg)
  have ho : Odd p := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left (by omega))
  constructor
  · intro hr
    rcases represents_of_square p hs with ha|⟨x,y,hb⟩
    · exact ha
    · have hy := Rays.q2_odd hb ho
      have hx : Odd (4*x+y) := by
        obtain ⟨a,ha⟩ := hy
        exact ⟨2*x+a, by omega⟩
      have H := h 8 (4*x+y) y (Or.inr ⟨rfl,hx,hy⟩) (by linear_combination 8*hb)
      exact False.elim ((by decide : (8:ℤ) ≠ 1) (H.mp hr))
  · rintro ⟨x,y,ha⟩
    have hy : Even y := by
      by_contra hn'
      obtain ⟨v,hv⟩ := Int.not_even_iff_odd.mp hn'
      obtain ⟨z,hz⟩ := ho
      have hp2 : (p:ℤ)=2*(z:ℤ)+1 := by exact_mod_cast hz
      have he : Even (x*(x+1)) := by
        rcases Int.even_or_odd x with he|⟨a,he⟩
        · exact he.mul_right _
        · exact Even.mul_left (show Even (x+1) from ⟨a+1,by omega⟩) _
      obtain ⟨a,h⟩ := he
      have : (p:ℤ) = 2*(a+x*v+3*y^2) := by linear_combination -ha + h + x*hv
      omega
    obtain ⟨v,hv⟩ := hy
    refine (h 1 (x+v) v (Or.inl rfl) ?_).mpr rfl
    rw [hv] at ha
    linear_combination ha

end Level23
