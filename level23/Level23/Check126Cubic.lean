module
public import Level23.CellArtLifts
public import Level23.CellArtCyclotomic

/-! A non-self-dual test for Frobenius conventions. The order-three
character factors through reduction of the 7-adic cyclotomic character.
It distinguishes the two lifts at 2; self-dual S₃ tests cannot do so. -/
@[expose] public section
open NumberField Level23.Artin
namespace Level23.LineB.Conventions
open Tate
noncomputable section

local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Qbar" => AlgebraicClosure ℚ

def exponent (a : ZMod 7) : ZMod 3 :=
  if a = 1 ∨ a = 6 then 0 else if a = 2 ∨ a = 5 then 1 else 2

theorem addition : ∀ a b : ZMod 7, a ≠ 0 → b ≠ 0 →
    exponent (a * b) = exponent a + exponent b := by decide

def residue : Absolute →* (ZMod 7)ˣ :=
  (Units.map PadicInt.toZMod.toMonoidHom).comp (cyclo 7)

def character (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3) : Absolute →* ℂ where
  toFun g := ζ ^ (exponent (residue g).val).val
  map_one' := by
    rw [map_one, Units.val_one, show exponent 1 = 0 by decide, ZMod.val_zero, pow_zero]
  map_mul' g h := by
    rw [map_mul, Units.val_mul, addition _ _ (residue g).ne_zero (residue h).ne_zero,
      ZMod.val_add, ← pow_add]
    conv_lhs => arg 2; arg 2; rw [hζ.eq_orderOf]
    exact pow_mod_orderOf ζ _

variable {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)

theorem cubed (g : Absolute) : character ζ hζ g ^ 3 = 1 := by
  change (ζ ^ _) ^ 3 = 1
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

theorem finite : (Set.range (character ζ hζ)).Finite := by
  apply (Set.finite_range (fun a : ZMod 3 => ζ ^ a.val)).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨exponent (residue g).val,rfl⟩

variable (Q : Ideal (𝓞 Qbar)) [Q.IsPrime] {p : ℕ} [Fact p.Prime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

include p in
theorem inertia (hne : p ≠ 7) {g : Absolute} (hg : g ∈ Q.inertia Absolute) :
    character ζ hζ g = 1 := by
  change ζ ^ (exponent (PadicInt.toZMod (cyclo 7 g).val)).val = 1
  rw [cyclo_inertia 7 Q hne hg,Units.val_one,map_one,
    show exponent 1 = 0 by decide,ZMod.val_zero,pow_zero]

theorem frob (hne : p ≠ 7) {g : Absolute} (hg : IsArithFrobAt ℤ g Q) :
    character ζ hζ g = ζ ^ (exponent (p : ZMod 7)).val := by
  change ζ ^ (exponent (PadicInt.toZMod (cyclo 7 g).val)).val = _
  rw [cyclo_frob 7 Q hne hg,map_natCast]

theorem at_two [Q.LiesOver (Ideal.span {(2 : ℤ)})] {g : Absolute}
    (hg : IsArithFrobAt ℤ g Q) :
    character ζ hζ g = ζ ∧ character ζ hζ g⁻¹ = ζ^2 ∧
    character ζ hζ g ≠ character ζ hζ g⁻¹ := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Q.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by norm_num; infer_instance
  have a := frob hζ Q (p := 2) (by decide) hg
  rw [show (exponent ((2 : ℕ) : ZMod 7)).val = 1 by decide, pow_one] at a
  have b : character ζ hζ g⁻¹ = ζ^2 := by
    have e : character ζ hζ g⁻¹ * ζ = 1 := by
      have d := map_mul (character ζ hζ) g⁻¹ g
      rw [inv_mul_cancel,map_one,a] at d
      exact d.symm
    apply mul_right_cancel₀ (hζ.ne_zero (by decide))
    rw [e,← pow_succ,hζ.pow_eq_one]
  refine ⟨a,b,?_⟩
  rw [a,b]
  intro c
  have := hζ.pow_inj (i := 1) (j := 2) (by decide) (by decide) (by simpa using c)
  contradiction

end
end Level23.LineB.Conventions
