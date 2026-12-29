module
public import Level23.Normalize

/-! The unit correction on the reciprocity symbol vanishes when 3 divides X. -/
@[expose] public section
namespace Level23.Normalize

theorem unit_correction {p : ℕ} {k m X Y : ℤ}
    (h : Good p k m X Y) (hx : (3:ℤ) ∣ X) :
    (9:ℤ) ∣ (p:ℤ)^2 + 1 - 8*Y^2 := by
  obtain ⟨he,hk,hm,hy⟩ := h
  have hh : ((k:ZMod 9)*m^3)^2 = 1 := by
    rcases hk with rfl|⟨rfl,_⟩ <;> rcases hm with rfl|⟨rfl,_⟩ <;> decide
  have hx0 : (X:ZMod 9)^2 = 0 := by
    obtain ⟨w,rfl⟩ := hx
    rw [Int.cast_mul, mul_pow, show ((3:ℤ):ZMod 9)^2=0 by decide,zero_mul]
  have hy0 : 3*(Y:ZMod 9) ≠ 0 := by
    intro hyz
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*Y) 9).mp (by simpa using hyz)
    norm_num at this
    omega
  have hp := congrArg (fun t : ℤ ↦ (t : ZMod 9)) he
  push_cast at hp
  rw [hx0,zero_add] at hp
  have hall : ∀ y : ZMod 9, 3*y ≠ 0 → (23*y^2)^2 + 1 = 8*y^2 := by decide
  have ht := hall _ hy0
  rw [hp, mul_pow,hh,one_mul] at ht
  change ((9:ℕ):ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero.mpr ht

end Level23.Normalize
