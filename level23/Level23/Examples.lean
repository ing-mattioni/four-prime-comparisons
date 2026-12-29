module
public import Level23.Trace

/-! Individual prime checks cover the table in the paper and both split cases. -/
@[expose] public section
namespace Level23

theorem sample (p : ℕ) [hp : Fact p.Prime]
    (h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 23 ∨ p = 59) :
    e p = (rootCount p : ℤ)-1 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [e_secondary (p := 2) (x := 1) (y := 0) (by norm_num), rootCount_two]
    norm_num
  · rw [e_secondary (p := 3) (x := 0) (y := 1) (by norm_num),
      rootCount_zero_iff.mpr (by decide +revert : ¬∃ x : ZMod 3, x^3-x-1=0)]
    norm_num
  · apply inert_correspondence
    unfold IsSquare
    decide +revert
  · apply inert_correspondence
    unfold IsSquare
    decide +revert
  · rw [e_secondary (p := 13) (x := 2) (y := 1) (by norm_num),
      rootCount_zero_iff.mpr (by decide +revert : ¬∃ x : ZMod 13, x^3-x-1=0)]
    norm_num
  · have := ramified
    omega
  · have hs : IsSquare (-23 : ZMod 59) := ⟨6,by decide +revert⟩
    rw [e_principal (p := 59) (by decide +revert) ⟨5,2,by norm_num⟩,
      (split_three_iff (by decide +revert) hs).mpr ⟨4,by decide +revert⟩]
    norm_num

end Level23
