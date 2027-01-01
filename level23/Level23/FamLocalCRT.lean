module
public import Level23.FamLocalScale

/-! CRT factorization retains a primitive additive character on each factor.
The same pair of projected characters works for every scalar multiplier. -/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily.Binary
noncomputable section

variable {u v : ℕ}
    (h : u.Coprime v) (ψ : AddChar (ZMod (u*v)) ℂ)

def leftChar (h : u.Coprime v) (ψ : AddChar (ZMod (u*v)) ℂ) : AddChar (ZMod u) ℂ where
  toFun x := ψ ((ZMod.chineseRemainder h).symm (x,0))
  map_zero_eq_one' := by
    change ψ ((ZMod.chineseRemainder h).symm 0) = _
    rw [map_zero,AddChar.map_zero_eq_one]
  map_add_eq_mul' x y := by
    rw [show (x+y,(0 : ZMod v)) = (x,0)+(y,0) by simp,map_add,AddChar.map_add_eq_mul]

def rightChar (h : u.Coprime v) (ψ : AddChar (ZMod (u*v)) ℂ) : AddChar (ZMod v) ℂ where
  toFun x := ψ ((ZMod.chineseRemainder h).symm (0,x))
  map_zero_eq_one' := by
    change ψ ((ZMod.chineseRemainder h).symm 0) = _
    rw [map_zero,AddChar.map_zero_eq_one]
  map_add_eq_mul' x y := by
    rw [show ((0 : ZMod u),x+y) = (0,x)+(0,y) by simp,map_add,AddChar.map_add_eq_mul]

theorem leftChar_injective (hψ : Function.Injective ψ) : Function.Injective (leftChar h ψ) := by
  intro x y he
  exact congrArg Prod.fst ((ZMod.chineseRemainder h).symm.injective (hψ he))

theorem rightChar_injective (hψ : Function.Injective ψ) : Function.Injective (rightChar h ψ) := by
  intro x y he
  exact congrArg Prod.snd ((ZMod.chineseRemainder h).symm.injective (hψ he))

variable [NeZero u] [NeZero v]

theorem sum_crt (A B C a : ℤ) :
    sum (A : ZMod (u*v)) B C a ψ =
    sum (A : ZMod u) B C a (leftChar h ψ) * sum (A : ZMod v) B C a (rightChar h ψ) := by
  let e := ZMod.chineseRemainder h
  let f := (e.toEquiv.prodCongr e.toEquiv).trans (Equiv.prodProdProdComm _ _ _ _)
  rw [sum,sum,sum,Fintype.sum_mul_sum,← Fintype.sum_prod_type']
  apply Fintype.sum_equiv f
  intro z
  change ψ _ = ψ (e.symm (_,0)) * ψ (e.symm (0,_))
  rw [← AddChar.map_add_eq_mul,← map_add]
  apply congrArg ψ
  apply e.injective
  simp only [e.apply_symm_apply,form,map_intCast,map_mul,map_add,map_pow]
  apply Prod.ext
  · simp [f]
  · simp [f]

end
end Level23.Artin.CubicFamily.Binary
