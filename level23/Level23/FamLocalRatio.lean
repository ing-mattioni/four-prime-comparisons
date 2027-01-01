module
public import Level23.FamLocalCRT
public import Level23.FamLocalGaussPrime
public import Level23.FamLocalNebentypus

/-! Quadratic multiplier for the Gauss sums of binary forms of squarefree
discriminant −N at all moduli N b with b odd and coprime to N. -/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section

namespace Binary
variable {A B C : ℤ} {N : ℕ}

theorem prime_degeneration (hN : 4*A*C-B^2 = (N : ℤ)) (hs : Squarefree N)
    (p : ℕ) [hp : Fact p.Prime] (hd : p ∣ N) :
    (4 : ZMod p)*A*C-B^2 = 0 ∧ ((A : ZMod p) ≠ 0 ∨ (C : ZMod p) ≠ 0) := by
  have he := congrArg (Int.castRingHom (ZMod p)) hN
  simp only [Int.coe_castRingHom,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    Int.cast_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hd] at he
  refine ⟨he,?_⟩
  by_contra! h
  obtain ⟨hA,hC⟩ := h
  rw [hA,mul_zero,zero_mul,zero_sub,neg_eq_zero,sq_eq_zero_iff] at he
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hA hC he
  apply Nat.squarefree_iff_prime_squarefree.mp hs p hp.out
  rw [← Int.natCast_dvd_natCast, Nat.cast_mul,← hN,sq]
  exact dvd_sub (mul_dvd_mul (dvd_mul_of_dvd_right hA _) hC) (mul_dvd_mul he he)

theorem sum_discriminant (hN : 4*A*C-B^2 = (N : ℤ)) (hs : Squarefree N)
    (a : ℤ) (n : ℕ) [hn : NeZero n] (hd : n ∣ N) (ho : Odd n) (ha : IsCoprime a (n : ℤ))
    (ψ : AddChar (ZMod n) ℂ) (hψ : Function.Injective ψ) :
    sum (A : ZMod n) B C a ψ = (jacobiSym a n : ℂ)*sum (A : ZMod n) B C 1 ψ := by
  revert hn hd ho ha ψ
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => intro _ _ ho; exact (ho.pos.ne' rfl).elim
  | one =>
    intro hn hd ho ha ψ hψ
    rw [jacobiSym.one_right, Int.cast_one,one_mul,show (a : ZMod 1) = 1 from Subsingleton.elim _ _]
  | prime_pow p k hp hk =>
    intro hn hd
    have hk1 := ((hs.squarefree_of_dvd hd).eq_zero_or_one_of_pow_of_not_isUnit
      (Nat.prime_iff.mp hp).not_isUnit).resolve_left hk.ne'
    subst k
    revert hn hd
    rw [pow_one]
    intro hn hd ho ha ψ hψ
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨he,hac⟩ := prime_degeneration hN hs p hd
    have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact ho.ne_two_of_dvd_nat dvd_rfl
    have hu := ((ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr ha.symm).ne_zero
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym]
    exact rank_one_ratio ψ hψ _ _ _ _ hF hac he hu
  | coprime u v hu hv huv ih ih' =>
    intro hn hd ho ha ψ hψ
    let _ : NeZero u := ⟨by omega⟩
    let _ : NeZero v := ⟨by omega⟩
    have hu' := dvd_mul_right u v
    have hv' := dvd_mul_left v u
    rw [Nat.cast_mul] at ha
    obtain ⟨ha',ha''⟩ := IsCoprime.mul_right_iff.mp ha
    have hl := ih (hu'.trans hd) (ho.of_dvd_nat hu') ha' (leftChar huv ψ)
      (leftChar_injective huv ψ hψ)
    have hr := ih' (hv'.trans hd) (ho.of_dvd_nat hv') ha'' (rightChar huv ψ)
      (rightChar_injective huv ψ hψ)
    have h1 := sum_crt huv ψ A B C 1
    simp only [Int.cast_one] at h1
    rw [sum_crt huv ψ A B C a,h1,hl,hr,jacobiSym.mul_right,Int.cast_mul]
    ring

end Binary

theorem gaussBinary_ratio (A B C a : ℤ) (c N b : ℕ) [NeZero c] (hN : 4*A*C-B^2 = (N : ℤ))
    (hs : Squarefree N) (hc : c = N*b) (hb : N.Coprime b)
    (ho : Odd c) (ha : IsCoprime a (c : ℤ)) :
    gaussBinary A B C a c = (jacobiSym a N : ℂ)*gaussBinary A B C 1 c := by
  subst c
  have hn := dvd_mul_right N b
  have hb' := dvd_mul_left b N
  let _ : NeZero N := ⟨hs.ne_zero⟩
  let _ : NeZero b := ⟨(ho.of_dvd_nat hb').pos.ne'⟩
  rw [Nat.cast_mul] at ha
  obtain ⟨ha',ha''⟩ := IsCoprime.mul_right_iff.mp ha
  let ψ : AddChar (ZMod (N*b)) ℂ := ZMod.stdAddChar
  have hψ : Function.Injective ψ := ZMod.injective_stdAddChar
  have hl := Binary.sum_discriminant hN hs a N (dvd_refl N) (ho.of_dvd_nat hn) ha'
    (Binary.leftChar hb ψ) (Binary.leftChar_injective hb ψ hψ)
  have hr := Binary.sum_mod A B C a b N (Binary.rightChar hb ψ) hN (ho.of_dvd_nat hb') ha''
    (fun p hp h hp' => (hp.not_dvd_one (hb ▸ Nat.dvd_gcd hp' h : p ∣ 1)).elim)
  rw [Binary.gaussBinary_eq,Binary.gaussBinary_eq,Binary.sum_crt hb ψ A B C a,
    Binary.sum_crt hb ψ A B C 1,hl,hr,Int.cast_one,Int.cast_one,mul_assoc]

end
end Level23.Artin.CubicFamily
