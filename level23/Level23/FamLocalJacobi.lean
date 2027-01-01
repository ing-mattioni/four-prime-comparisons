module
public import Mathlib

/-!
The Jacobi symbol as a complex Dirichlet character. For any odd squarefree
level its conductor is exactly the level. Primitivity is shown directly by
testing a nonsquare at each prime, equal to one away from that prime.
-/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section

private theorem jacobi_congr {N : ℕ} {x y : ℤ} (h : (x : ZMod N) = y) :
    jacobiSym x N = jacobiSym y N :=
  jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' _ _ _).mp h)

/-- The Jacobi character at an arbitrary nonzero level, extended by zero on nonunits. -/
def jacobiCharacter (N : ℕ) [NeZero N] : DirichletCharacter ℂ N where
  toFun x := (jacobiSym (x.val : ℤ) N : ℂ)
  map_one' := by
    have h : jacobiSym ((1 : ZMod N).val : ℤ) N = jacobiSym 1 N :=
      jacobi_congr (by rw [Int.cast_natCast, ZMod.natCast_zmod_val,Int.cast_one])
    rw [h,jacobiSym.one_left,Int.cast_one]
  map_mul' x y := by
    have h : jacobiSym ((x*y).val : ℤ) N = jacobiSym (x.val * (y.val : ℤ)) N :=
      jacobi_congr (by simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val])
    rw [h,jacobiSym.mul_left,Int.cast_mul]
  map_nonunit' x hx := by
    have hg : ¬ x.val.Coprime N := fun h =>
      hx (by simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr h)
    have hz : jacobiSym (x.val : ℤ) N = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime,Int.gcd,Int.natAbs_natCast]
      exact hg
    rw [hz,Int.cast_zero]

theorem jacobiCharacter_int (N : ℕ) [NeZero N] (x : ℤ) :
    jacobiCharacter N x = (jacobiSym x N : ℂ) := by
  change (jacobiSym ((x : ZMod N).val : ℤ) N : ℂ) = _
  exact congrArg Int.cast (jacobi_congr (by rw [Int.cast_natCast,ZMod.natCast_zmod_val]))

theorem jacobiCharacter_quadratic (N : ℕ) [NeZero N] : (jacobiCharacter N).IsQuadratic := by
  intro x
  change (jacobiSym (x.val : ℤ) N : ℂ) = 0 ∨ (jacobiSym (x.val : ℤ) N : ℂ) = 1 ∨
    (jacobiSym (x.val : ℤ) N : ℂ) = -1
  rcases jacobiSym.trichotomy (x.val : ℤ) N with h|h|h <;> rw [h] <;> simp

private theorem jacobi_witness (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : k ≠ 0) (hpk : p.Coprime k) :
    ∃ x : ℕ, x ≡ 1 [MOD k] ∧ jacobiSym (x : ℤ) (p*k) = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨x,hx,hx'⟩ := Nat.chineseRemainder hpk r.val 1
  have ha : jacobiSym (x : ℤ) p = -1 := by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one, Int.cast_natCast,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx, ZMod.natCast_zmod_val]
    exact hr
  have hb : jacobiSym (x : ℤ) k = jacobiSym 1 k := jacobi_congr (by
    rw [Int.cast_natCast,(ZMod.natCast_eq_natCast_iff _ _ _).mpr hx',Nat.cast_one,Int.cast_one])
  exact ⟨x,hx',by rw [jacobiSym.mul_right' _ hp.ne_zero hk,ha,hb,jacobiSym.one_left,mul_one]⟩

theorem jacobiCharacter_primitive (N : ℕ) [NeZero N] (ho : Odd N) (hs : Squarefree N) :
    (jacobiCharacter N).IsPrimitive := by
  let χ := jacobiCharacter N
  let d := χ.conductor
  obtain ⟨hd,χ',hχ⟩ := χ.factorsThrough_conductor
  obtain ⟨t,ht⟩ := hd
  change N = d*t at ht
  change d = N
  by_contra hn
  obtain ⟨p,hp,u,hu⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by
    intro ht'
    rw [ht',mul_one] at ht
    exact hn ht.symm)
  have he : N = p * (d*u) := by rw [ht,hu,mul_left_comm]
  have hp2 : p ≠ 2 := by
    intro hf
    exact (Nat.not_even_iff_odd.mpr ho) ⟨d*u,by rw [he,hf,two_mul]⟩
  have hk : d*u ≠ 0 := fun h => NeZero.ne N (by rw [he,h,mul_zero])
  have hpk : p.Coprime (d*u) := Nat.coprime_of_squarefree_mul (he ▸ hs)
  obtain ⟨x,hx,hj⟩ := jacobi_witness p (d*u) hp hp2 hk hpk
  rw [← he] at hj
  have hv : χ ((x : ℤ) : ZMod N) = -1 := by
    rw [show χ = jacobiCharacter N from rfl, jacobiCharacter_int, hj,Int.cast_neg,Int.cast_one]
  have hcop := (DirichletCharacter.apply_ne_zero_iff χ x).mp (by rw [hv]; norm_num)
  have hd1 : ((x : ℤ) : ZMod d) = 1 := by
    rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (hx.of_dvd (dvd_mul_right d u)), Nat.cast_one]
  rw [hχ, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop,hd1,map_one] at hv
  norm_num at hv

end
end Level23.Artin.CubicFamily
