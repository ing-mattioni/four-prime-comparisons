import TraceComparison.Spectrum

/-! Locating the next sign-field density strictly above 7/10. -/
namespace TraceComparison.Sign

def nextRows (m n : ℕ) (linked : Bool) : Prop :=
  linked = true ∧ ((m = 3 ∧ n = 4) ∨ (m = 12 ∧ n = 3))

private theorem narrow {m n : ℕ} {linked : Bool} (hm : 2 ≤ m)
    (hl : linked = true → 3 ∣ m) (h : 3 * den m n ≤ 32 * num m n linked) :
    (linked = false ∧ (m = 2 ∨ m = 3 ∨ m = 6)) ∨
    (linked = true ∧ (m = 3 ∨ m = 6 ∨ m = 12)) := by
  have bound : 3 * (24 * m) ≤ 32 * (A m linked + B m linked) := by
    apply Nat.le_of_mul_le_mul_right _ (mult_pos n)
    rw [Nat.mul_assoc 3, Nat.mul_assoc 32, Nat.add_mul]
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (fin_le_mult n)) _))
  cases linked <;> simp [A,B] at bound hl ⊢ <;>
    split at bound <;> split at bound <;> omega

theorem extended_table {m n : ℕ} {linked : Bool} (hm : 2 ≤ m)
    (hl : linked = true → 3 ∣ m) (h : 3 * den m n ≤ 32 * num m n linked) :
    (rows m n linked ∧ 3 * den m n < 32 * num m n linked) ∨
    (nextRows m n linked ∧ 3 * den m n = 32 * num m n linked) := by
  rcases narrow hm hl h with ⟨rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl⟩ <;>
    cases n <;> simp [den,num,A,B,mult,fin,rows,nextRows] at h ⊢ <;> omega

theorem spectrum_max {d : ℝ} (hd : spectrum d) : d ≤ 403/576 := by
  rcases hd with ⟨n,rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
  · have hh : family n ≤ 11/16 := sub_le_self _ (by positivity)
    linarith
  all_goals norm_num

theorem through_endpoint {m n : ℕ} {linked : Bool} (hm : 2 ≤ m)
    (hl : linked = true → 3 ∣ m) (h : density m n linked ≤ 45/64) :
    spectrum (density m n linked) ∨
    (nextRows m n linked ∧ density m n linked = 45/64) := by
  have hp : (0:ℝ) < den m n := by exact_mod_cast den_pos hm n
  have hu : 3/32 ≤ (num m n linked : ℝ) / den m n := by
    unfold density at h
    linarith
  have hk : 3 * (den m n : ℝ) ≤ 32 * num m n linked := by
    linarith only [(le_div_iff₀ hp).mp hu]
  rcases extended_table hm hl (n := n) (by exact_mod_cast hk) with ⟨hr,_⟩ | ⟨hr,he⟩
  · exact Or.inl (spectrum_of_rows hr)
  · have he' : 3 * (den m n : ℝ) = 32 * num m n linked := by exact_mod_cast he
    have hu' : (num m n linked : ℝ) / den m n = 3/32 :=
      (div_eq_iff hp.ne').mpr (by linarith)
    right; refine ⟨hr, ?_⟩
    rw [density, hu']; norm_num

theorem at_endpoint {m n : ℕ} {linked : Bool} (hm : 2 ≤ m)
    (hl : linked = true → 3 ∣ m) :
    density m n linked = 45/64 ↔ nextRows m n linked := by
  constructor
  · intro he
    rcases through_endpoint hm hl he.le with h | ⟨h,_⟩
    · linarith only [spectrum_max h, he]
    · exact h
  · rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
      norm_num [density, num, den, A, B, mult, fin]

end TraceComparison.Sign
