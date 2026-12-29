module
public import Level23.Trace

@[expose] public section

/-!
# Counting fixed roots by reduction to the prime field

The ambient field need not be finite. Its elements fixed by the
`p`-power map are exactly the image of the prime field.
-/

namespace Level23

/-- Three distinct roots exhaust the cubic, also in characteristics two and three. -/
theorem cubic_roots_of_injective {F : Type*} [Field F] (a : Fin 3 → F)
    (ha : Function.Injective a) (hr : ∀ i, (a i)^3 - a i - 1 = 0)
    (x : F) : x^3 - x - 1 = 0 ↔ ∃ i, a i = x := by
  constructor
  · intro hx
    by_contra! h
    have q (i : Fin 3) : (a i)^2 + a i*x + x^2 - 1 = 0 := by
      apply (mul_eq_zero.mp (show (a i - x) * ((a i)^2 + a i*x + x^2 - 1) = 0 by
        linear_combination hr i - hx)).resolve_left (sub_ne_zero.mpr (h i))
    have s (i : Fin 3) (hi : i ≠ 0) : a i + a 0 + x = 0 := by
      apply (mul_eq_zero.mp (show (a i - a 0) * (a i + a 0 + x) = 0 by
        linear_combination q i - q 0)).resolve_left (sub_ne_zero.mpr (ha.ne hi))
    have he : a 1 = a 2 := by linear_combination s 1 (by decide) - s 2 (by decide)
    exact (by decide : (1 : Fin 3) ≠ 2) (ha he)
  · rintro ⟨i,rfl⟩
    exact hr i

theorem frob_count (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [CharP F p]
    (a : Fin 3 → F) (ha : Function.Injective a)
    (hr : ∀ x : F, x^3 - x - 1 = 0 ↔ ∃ i, a i = x)
    (σ : Equiv.Perm (Fin 3)) (hs : ∀ i, a (σ i) = a i ^ p) :
    (Finset.univ.filter (fun i ↦ σ i = i)).card = rootCount p := by
  classical
  let j : ZMod p →+* F := ZMod.castHom (m := p) dvd_rfl F
  have fixed (x : F) : x ^ p = x ↔ ∃ y : ZMod p, j y = x := by
    rw [← Subfield.mem_bot_iff_pow_eq_self F p, ← ZMod.fieldRange_castHom_eq_bot p]
    exact RingHom.mem_fieldRange
  unfold rootCount
  rw [← Finset.card_image_of_injective _ ha, ← Finset.card_image_of_injective _ j.injective]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨y, hy⟩ := (fixed (a i)).mp ((hs i).symm.trans (congrArg a hi))
    refine ⟨y, j.injective ?_, hy⟩
    rw [map_sub, map_sub, map_pow, map_one, map_zero, hy]
    exact (hr _).mpr ⟨i, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' : (j y)^3 - j y - 1 = 0 := by
      simpa only [map_sub, map_pow, map_one, map_zero] using congrArg j hy
    obtain ⟨i, hi⟩ := (hr _).mp hy'
    refine ⟨i, ha ?_, hi⟩
    rw [hs, hi]
    exact (fixed _).mpr ⟨y, rfl⟩

/-- Reductions at 23 consist of one copy of 3 and two copies of 10.
The simple root gives a fixed point common to inertia and all lifts of
arithmetic Frobenius. The sum condition is the vanishing quadratic
coefficient of the cubic before reduction. -/
theorem common_fixed_point {F : Type*} [Field F] [CharP F 23]
    (a : Fin 3 → F) (hr : ∀ i, a i ^ 3 - a i - 1 = 0)
    (hs : a 0 + a 1 + a 2 = 0) :
    ∃ i : Fin 3, ∀ s : Equiv.Perm (Fin 3),
      (∀ j, a (s j) = a j ^ 23) ∨ (∀ j, a (s j) = a j) → s i = i := by
  let j : ZMod 23 →+* F := ZMod.castHom (m := 23) dvd_rfl F
  have h23 : (23 : F) = 0 := by simpa using CharP.cast_eq_zero F 23
  have reduced (i : Fin 3) : a i = 3 ∨ a i = 10 := by
    have h : (a i - 3) * (a i - 10)^2 = 0 := by
      linear_combination hr i - ((a i)^2 - 7*a i + 13) * h23
    simpa [mul_eq_zero, sub_eq_zero] using h
  have h9 : (9 : F) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using j.injective.ne (by decide : (9 : ZMod 23) ≠ 0)
  have h16 : (16 : F) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using j.injective.ne (by decide : (16 : ZMod 23) ≠ 0)
  have h30 : (30 : F) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using j.injective.ne (by decide : (30 : ZMod 23) ≠ 0)
  have hne : (10 : F) ≠ 3 := by
    simpa only [map_ofNat] using j.injective.ne (by decide : (10 : ZMod 23) ≠ 3)
  have split : (a 0 = 3 ∧ a 1 = 10 ∧ a 2 = 10) ∨
      (a 0 = 10 ∧ a 1 = 3 ∧ a 2 = 10) ∨ (a 0 = 10 ∧ a 1 = 10 ∧ a 2 = 3) := by
    rcases reduced 0 with h0 | h0 <;> rcases reduced 1 with h1 | h1 <;>
      rcases reduced 2 with h2 | h2 <;> norm_num [h0, h1, h2] at hs ⊢
    all_goals contradiction
  have unique : ∃ i : Fin 3, a i = 3 ∧ ∀ t, a t = 3 → t = i := by
    rcases split with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
    · refine ⟨0,h0,fun t ↦ ?_⟩
      fin_cases t <;> simp [h0,h1,h2,hne]
    · refine ⟨1,h1,fun t ↦ ?_⟩
      fin_cases t <;> simp [h0,h1,h2,hne]
    · refine ⟨2,h2,fun t ↦ ?_⟩
      fin_cases t <;> simp [h0,h1,h2,hne]
  obtain ⟨i,hi,hu⟩ := unique
  refine ⟨i,fun s h ↦ hu _ ?_⟩
  rcases h with hf | hI
  · rw [hf, hi, ← frobenius_def, map_ofNat]
  · rw [hI, hi]

end Level23
