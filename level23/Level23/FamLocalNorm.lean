module
public import Mathlib

/-!
For odd modulus c, a unit a is represented by x² + N y² provided
its reduction at each prime dividing both N and c is square.
A scalar Newton correction lifts the norm equation across prime powers.
-/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily.Binary
noncomputable section

/-- Each correction replaces the error by a multiple of its square. -/
theorem lift_square {R : Type*} [CommRing R] {a s : R} (ha : IsUnit (2*a))
    (n : ℕ) (hn : (a-s)^(n+1) = 0) : ∃ t : R, s*t^2 = a := by
  induction n generalizing s with
  | zero =>
    rw [zero_add,pow_one,sub_eq_zero] at hn
    exact ⟨1,by rw [hn,one_pow,mul_one]⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ha.exists_right_inv
    let u := 1 + (a-s)*b
    have hu : a - s*u^2 = (a-s)^2 * (b*(2-s*b)) := by
      unfold u
      linear_combination -(a-s)*hb
    have hh : (a - s*u^2)^(n+1) = 0 := by
      rw [hu,mul_pow,← pow_mul,pow_eq_zero_of_le (by omega : n + 1 + 1 ≤ 2*(n+1)) hn,zero_mul]
    obtain ⟨v,hv⟩ := ih hh
    exact ⟨u*v,by rw [mul_pow,← mul_assoc,hv]⟩

open Polynomial in
theorem norm_prime (p : ℕ) [Fact p.Prime] (ho : Odd p) (N a : ZMod p)
    (hs : N = 0 → IsSquare a) :
    ∃ x y : ZMod p, x^2 + N*y^2 = a := by
  by_cases hn : N = 0
  · obtain ⟨x,hx⟩ := hs hn
    exact ⟨x,0,by rw [hn,zero_mul,add_zero,sq,← hx]⟩
  let f : (ZMod p)[X] := X ^ 2 - C a
  let g : (ZMod p)[X] := C N * X ^ 2
  obtain ⟨x,y,h⟩ := FiniteField.exists_root_sum_quadratic (f := f) (g := g)
    (degree_X_pow_sub_C (by decide) _) (degree_C_mul_X_pow _ hn)
    (by rw [ZMod.card,Nat.odd_iff.mp ho])
  simp only [f,g,eval_sub,eval_pow,eval_X,eval_C,eval_mul] at h
  exact ⟨x,y,by linear_combination h⟩

theorem norm_prime_power (p k : ℕ) [Fact p.Prime] (ho : Odd p) (N a : ℤ)
    (ha : IsUnit (a : ZMod (p^k))) (hs : (N : ZMod p) = 0 → IsSquare (a : ZMod p)) :
    ∃ x y : ZMod (p^k), x^2 + (N : ZMod (p^k))*y^2 = a := by
  obtain ⟨x,y,hxy⟩ := norm_prime p ho N a hs
  let z : ℤ := a - ((x.val : ℤ)^2 + N*(y.val : ℤ)^2)
  have hz : (p : ℤ) ∣ z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [z,Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_add,Int.cast_mul,
      ZMod.natCast_zmod_val,hxy,sub_self]
  have hz' : (z : ZMod (p^k))^(k+1) = 0 := by
    rw [pow_succ,← Int.cast_pow,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (show ((p^k : ℕ) : ℤ) ∣ z^k from by rw [Nat.cast_pow]; exact pow_dvd_pow_of_dvd hz _),zero_mul]
  have h2 : IsUnit (2 : ZMod (p^k)) := by
    rw [← Nat.cast_ofNat (R := ZMod (p^k)) (n := 2),ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_two_left.mpr ho).pow_right _
  simp only [z,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_natCast] at hz'
  obtain ⟨t,ht⟩ := lift_square (h2.mul ha) k hz'
  exact ⟨x.val*t,y.val*t,by rw [← ht]; ring⟩

/-- Local-to-global norm criterion, allowing repeated primes in the modulus. -/
theorem norm_mod (c : ℕ) (ho : Odd c) (N a : ℤ)
    (ha : IsUnit (a : ZMod c))
    (hs : ∀ (p : ℕ), p.Prime → p ∣ c → (N : ZMod p) = 0 → IsSquare (a : ZMod p)) :
    ∃ x y : ZMod c, x^2 + (N : ZMod c)*y^2 = a := by
  induction c using Nat.recOnPosPrimePosCoprime with
  | zero => exact (ho.pos.ne' rfl).elim
  | one => exact ⟨0,0,Subsingleton.elim _ _⟩
  | prime_pow p k hp hk =>
    have hd := dvd_pow_self p hk.ne'
    let _ : Fact p.Prime := ⟨hp⟩
    exact norm_prime_power p k (ho.of_dvd_nat hd) N a ha (hs p hp hd)
  | coprime u v _ _ huv ih ih' =>
    let e := ZMod.chineseRemainder huv
    have hu : IsUnit (a : ZMod u) := by
      simpa only [map_intCast] using ha.map (ZMod.castHom (dvd_mul_right u v) (ZMod u))
    have hv : IsUnit (a : ZMod v) := by
      simpa only [map_intCast] using ha.map (ZMod.castHom (dvd_mul_left v u) (ZMod v))
    obtain ⟨x,y,h⟩ := ih (ho.of_dvd_nat (dvd_mul_right u v)) hu
      (fun p hp hd => hs p hp (hd.trans (dvd_mul_right u v)))
    obtain ⟨x',y',h'⟩ := ih' (ho.of_dvd_nat (dvd_mul_left v u)) hv
      (fun p hp hd => hs p hp (hd.trans (dvd_mul_left v u)))
    refine ⟨e.symm (x,x'),e.symm (y,y'),e.injective ?_⟩
    rw [map_add,map_mul,map_pow,map_pow,e.apply_symm_apply,e.apply_symm_apply,map_intCast,
      map_intCast]
    exact Prod.ext h h'

end
end Level23.Artin.CubicFamily.Binary
