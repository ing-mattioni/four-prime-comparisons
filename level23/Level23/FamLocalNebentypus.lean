module
public import Level23.FamLocalDet
public import Level23.FamLocalJacobi
public import Level23.FamLocalOrder

/-!
For odd m, writing Δ(m) = a² D with D squarefree gives D ≡ 1 mod 8.
The Nebentypus is the primitive odd quadratic character modulo |D|.
The factor at 2 has determinant +1. The equality at odd primes includes
index primes without identifying polynomial and field ramification.
-/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section

def nebentypus (D : ℤ) : DirichletCharacter ℂ D.natAbs :=
  if h : NeZero D.natAbs then @jacobiCharacter _ h else 1

variable (m : Parameter) {a D : ℤ}

theorem nebentypus_int (hD : D < 0) (x : ℤ) :
    nebentypus D x = (jacobiSym x D.natAbs : ℂ) := by
  let h : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD.ne⟩
  rw [nebentypus,dite_eq_left h,jacobiCharacter_int]

theorem nebentypus_quadratic (hD : D < 0) : (nebentypus D).IsQuadratic := by
  let h : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD.ne⟩
  rw [nebentypus,dite_eq_left h]
  exact jacobiCharacter_quadratic _

theorem nebentypus_primitive (he : a ^ 2 * D = Δ m) (hs : Squarefree D) :
    (nebentypus D).IsPrimitive := by
  let h : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr (negative_factor m he).ne⟩
  rw [nebentypus,dite_eq_left h]
  have := level_mod_eight m he
  exact jacobiCharacter_primitive _ (Nat.odd_iff.mpr (by omega)) (Int.squarefree_natAbs.mpr hs)

theorem nebentypus_odd (he : a ^ 2 * D = Δ m) : (nebentypus D).Odd := by
  have := level_mod_eight m he
  have hh := nebentypus_int (negative_factor m he) (-1)
  rw [Int.cast_neg,Int.cast_one,jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_eq_if_mod_four,ite_eq_right (by omega : D.natAbs % 2 ≠ 0),
    ite_eq_right (by omega : D.natAbs % 4 ≠ 1),Int.cast_neg,Int.cast_one] at hh
  exact hh

theorem reciprocity_odd_level (he : a ^ 2 * D = Δ m) {p : ℕ} (hp : Odd p) :
    jacobiSym (p : ℤ) D.natAbs = jacobiSym D p := by
  have := level_mod_eight m he
  have hd : D.natAbs % 4 = 3 := by omega
  have hp' := Nat.odd_iff.mp hp
  have ht : D = -(D.natAbs : ℤ) := by rw [Int.natCast_natAbs,abs_of_neg (negative_factor m he),neg_neg]
  calc
    _ = jacobiSym (-(D.natAbs : ℤ)) p := by
      rw [jacobiSym.neg _ hp,ZMod.χ₄_nat_eq_if_mod_four,ite_eq_right (by omega : p % 2 ≠ 0)]
      by_cases h : p % 4 = 1
      · rw [ite_eq_left h,one_mul,jacobiSym.quadratic_reciprocity_one_mod_four h
          (Nat.odd_iff.mpr (by omega))]
      · rw [ite_eq_right h,neg_one_mul,jacobiSym.quadratic_reciprocity_three_mod_four
          (by omega : p % 4 = 3) hd]
    _ = _ := congrArg (fun z => jacobiSym z p) ht.symm

theorem detTerm_jacobi (he : a ^ 2 * D = Δ m) (p : ℕ) [hp : Fact p.Prime] :
    jacobiSym (p : ℤ) D.natAbs = detTerm m D p := by
  have := level_mod_eight m he
  by_cases hp2 : p = 2
  · subst p
    have hz : ¬ 2 ∣ D.natAbs := by omega
    rw [Nat.cast_ofNat,jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₈_nat_eq_if_mod_eight,ite_eq_right (by omega : D.natAbs % 2 ≠ 0),
      ite_eq_left (Or.inr this),detTerm,code,dite_eq_left hp.out,ite_eq_right hz,
      ite_eq_right (two_family m).1,(two_family m).2]
    decide
  rw [reciprocity_odd_level m he (hp.out.odd_of_ne_two hp2)]
  have heq : jacobiSym D p = 0 ↔ p ∣ D.natAbs := by
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_zero_iff,
      ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
  by_cases hd : p ∣ D.natAbs
  · rw [heq.mpr hd,(det_zero m D p).mpr hd]
  have h2 : code m D p ≠ 2 := by
    intro h
    apply hd
    exact (det_zero m D p).mp (by rw [detTerm,ite_eq_left h])
  rw [detTerm,ite_eq_right h2]
  simp only [code_one_iff_nonsquare m he p hp2 hd,
    ← ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
  rcases jacobiSym.trichotomy D p with h|h|h
  · exact (hd (heq.mp h)).elim
  · rw [h]; decide
  · rw [h]; decide

theorem nebentypus_prime (he : a ^ 2 * D = Δ m) (p : ℕ) [Fact p.Prime] :
    nebentypus D p = (detTerm m D p : ℂ) := by
  rw [← Int.cast_natCast,nebentypus_int (negative_factor m he),detTerm_jacobi m he]

end
end Level23.Artin.CubicFamily
