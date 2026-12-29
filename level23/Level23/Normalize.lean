module
public import Level23.Reciprocity

/-!
Normalize the two forms and ensure that 3 does not divide the second
coordinate, without using a supplementary reciprocity law at 3.
-/
@[expose] public section
namespace Level23
namespace Normalize
variable {p : ℕ} [hp : Fact p.Prime]

def Good (p : ℕ) (k m X Y : ℤ) : Prop :=
  X^2+23*Y^2=k*m^3*p ∧ (k=1 ∨ (k=8 ∧ Odd X ∧ Odd Y)) ∧
  (m=1 ∨ (m=101 ∧ ¬(101:ℤ) ∣ Y)) ∧ ¬(3:ℤ) ∣ Y

/-- Only representations in which 3 does not divide Y remain. -/
def ReducedLaw (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ k m X Y : ℤ, Good p k m X Y → (Test p X Y ↔ k=1)

private theorem nz {l : ℕ} (hl : Nat.Prime l) (hn : p ≠ l) : ¬ (l:ℤ) ∣ (p:ℤ) := by
  intro hd
  exact hn ((Nat.prime_dvd_prime_iff_eq hl hp.out).mp (by exact_mod_cast hd)).symm

private theorem scale_ne (hp3 : 3 < p) (h101 : p ≠ 101)
    (k m : ℤ) (hk : k=1 ∨ k=8) (hm : m=1 ∨ m=101) :
    ¬ (p:ℤ) ∣ k*m^3 := by
  have h2 : ¬(p:ℤ) ∣ 2 := by
    intro hd
    exact (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 2)).mp
      (by exact_mod_cast hd))
  have h1 : ¬(p:ℤ) ∣ 101 := by
    intro hd
    exact h101 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 101)).mp
      (by exact_mod_cast hd))
  have h0 : ¬(p:ℤ) ∣ 1 := fun hd ↦ hp.out.not_dvd_one (by exact_mod_cast hd)
  have hp' := Nat.prime_iff_prime_int.mp hp.out
  intro hd
  rcases hp'.dvd_or_dvd hd with h|h
  · rcases hk with rfl|rfl
    · exact h0 h
    · exact h2 (hp'.dvd_of_dvd_pow (n:=3) (by norm_num; exact h))
  · have := hp'.dvd_of_dvd_pow h
    rcases hm with rfl|rfl
    · exact h0 this
    · exact h1 this

theorem good_test (hp3 : 3 < p) (hn : p ≠ 23) (h101 : p ≠ 101)
    {k m X Y : ℤ} (hg : Good p k m X Y) : HasRoot p ↔ Test p X Y := by
  obtain ⟨he,hk,hm,_⟩ := hg
  have hs := scale_ne hp3 h101 k m (by tauto) (by tauto)
  have hz : (X:ZMod p)^2 + 23*(Y:ZMod p)^2=0 := by
    have := congrArg (fun t : ℤ ↦ (t : ZMod p)) he
    simpa using this
  have hy : (Y:ZMod p) ≠ 0 := by
    intro hy
    have hx : (X:ZMod p)=0 := by simpa [hy] using hz
    obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd X p).mp hx
    obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd Y p).mp hy
    rw [hx,hy] at he
    have hn0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    exact hs ⟨x^2+23*y^2,mul_left_cancel₀ hn0 (by linear_combination -he)⟩
  have h6 : (6:ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa)
    rcases hp.out.dvd_mul.mp (show p ∣ 2*3 by simpa using hd) with h2|h3
    · have := Nat.le_of_dvd (by decide) h2
      omega
    · have := Nat.le_of_dvd (by decide) h3
      omega
  have h23 : (23:ZMod p) ≠ 0 := by
    intro h
    exact hn ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 23)).mp
      ((ZMod.natCast_eq_zero_iff 23 p).mp (by simpa)))
  exact homogeneous hz hy h23 h6

private theorem coprime_scale {l : ℕ} (hl : Nat.Prime l) (hne : p ≠ l)
    (hl2 : l ≠ 2) {k : ℤ} (hk : k=1 ∨ k=8) : ¬ (l:ℤ) ∣ k*p := by
  intro hd
  have hh := Nat.prime_iff_prime_int.mp hl
  have h := (hh.dvd_or_dvd hd).resolve_right (nz hl hne)
  rcases hk with rfl|rfl
  · exact hl.not_dvd_one (by exact_mod_cast h)
  · have h2 : (l:ℤ) ∣ 2 := hh.dvd_of_dvd_pow (n:=3) (by norm_num; exact h)
    exact hl2 ((Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 2)).mp (by exact_mod_cast h2))

theorem move (hp3 : 3 < p) (h101 : p ≠ 101) {k X Y : ℤ}
    (hk : k=1 ∨ (k=8 ∧ Odd X ∧ Odd Y)) (he : X^2+23*Y^2=k*p) :
    ∃ m U V : ℤ, Good p k m U V := by
  by_cases h3 : (3:ℤ) ∣ Y
  · have hk' : k=1 ∨ k=8 := by tauto
    have hnp := coprime_scale (by decide : Nat.Prime 101) h101 (by decide) hk'
    have hnt := coprime_scale (p := p) (by decide : Nat.Prime 3) (by omega) (by decide) hk'
    let U := -801*X+2990*Y
    let V := -130*X-801*Y
    refine ⟨101,U,V,?_,?_,Or.inr ⟨rfl,?_⟩,?_⟩
    · unfold U V
      linear_combination 101^3*he
    · rcases hk with h|⟨h,⟨a,ha⟩,⟨b,hb⟩⟩
      · exact Or.inl h
      · refine Or.inr ⟨h,⟨-801*a+2990*b+1094,?_⟩,⟨-130*a-801*b-466,?_⟩⟩ <;> dsimp [U,V] <;> omega
    · intro hd
      obtain ⟨j,hj⟩ := hd
      unfold V at hj
      apply hnp
      have hh : (101:ℤ) ∣ 130^2*(k*p) := by
        refine ⟨j*(130*X-801*Y) * (-1) + 101^2*Y^2,?_⟩
        linear_combination -(130:ℤ)^2*he + (-130*X+801*Y)*hj
      exact ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 101)).dvd_or_dvd hh).resolve_left
        (by decide)
    · intro hd
      unfold V at hd
      have hx : (3:ℤ) ∣ X := by omega
      apply hnt
      rw [← he]
      exact dvd_add (dvd_pow hx (by decide)) (dvd_mul_of_dvd_right (dvd_pow h3 (by decide)) _)
  · exact ⟨1,X,Y,by simpa using he,hk,Or.inl rfl,h3⟩

end Normalize
end Level23
