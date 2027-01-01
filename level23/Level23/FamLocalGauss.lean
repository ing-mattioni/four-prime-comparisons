module
public import Mathlib

/-! Quadratic Gauss sum of an integral binary form, with positive phase. -/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section

def gaussBinary (A B C a : ℤ) (c : ℕ) [NeZero c] : ℂ :=
  ∑ x : ZMod c, ∑ y : ZMod c, ZMod.stdAddChar ((a : ZMod c) * ((A : ZMod c)*x^2+(B : ZMod c)*x*y+(C : ZMod c)*y^2))

end
end Level23.Artin.CubicFamily
