module
public import Level23.ReductionLaw
public import Level23.Correction

/-!
The cube criterion at 2 in Eisenstein coordinates with ω²+ω+1 = 0.
The change of basis is s = 1+2ω. We must divide the two integral
coordinates before reducing modulo 2.
-/
@[expose] public section
namespace Level23
open Normalize

def CubeAtTwo (a b : ℤ) : Prop :=
  ∃ u v : ZMod 2, u^3+v^3-3*u*v^2 = a ∧ 3*u^2*v-3*u*v^2 = b

theorem cubeAtTwo_iff (a b : ℤ) : CubeAtTwo a b ↔ (2:ℤ) ∣ b := by
  have hall : ∀ A B : ZMod 2, (∃ u v : ZMod 2,
      u^3+v^3-3*u*v^2=A ∧ 3*u^2*v-3*u*v^2=B) ↔ B=0 := by decide
  exact (hall a b).trans (ZMod.intCast_zmod_eq_zero_iff_dvd b 2)

/-- The integral coordinates of (X - 3sY) / 2^e in the basis (1,ω).
The denominator is 2 in the odd-odd case. -/
def ResidueTwo (k X Y : ℤ) : Prop :=
  let f : ℤ := if k = 1 then 1 else 2
  CubeAtTwo ((X-3*Y)/f) ((-6*Y)/f)

theorem residueTwo_iff {p : ℕ} {k m X Y : ℤ} (hg : Good p k m X Y) :
    ResidueTwo k X Y ↔ k = 1 := by
  unfold ResidueTwo
  obtain ⟨_,hk,_⟩ := hg
  rcases hk with rfl|⟨rfl,_,⟨a,ha⟩⟩ <;> simp only [cubeAtTwo_iff] <;> norm_num <;> omega

/-- This transfer of cubic residuacity is the outstanding arithmetic assertion.
No assumption about the number of roots or the eta product occurs in it. -/
def Transfer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 < p → p ≠ 23 → p ≠ 101 →
  ∀ k m X Y : ℤ, Good p k m X Y → (Test p X Y ↔ ResidueTwo k X Y)

theorem via_transfer (ht : Transfer) :
    ∀ (p : ℕ) [Fact p.Prime], e p = (rootCount p : ℤ)-1 := by
  apply via_reduced_law
  intro p hp h3 h23 h101 k m X Y hg
  exact (ht p h3 h23 h101 k m X Y hg).trans (residueTwo_iff hg)

end Level23
