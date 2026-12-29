module
public import Level23.JacobiSum

/-! Reciprocity for the primary Eisenstein integer furnished by the Jacobi sum. -/
@[expose] public section
namespace Level23.Eisenstein.Integral
open Local
variable {q p : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime] {χ : MulChar (ZMod q) E}
  {a b n m : ℤ}

theorem prime_value (hχ : χ^3=1) (hnt : χ ≠ 1) (he : jacobiSum χ χ = a+z*b)
    (h3 : p ≠ 3) (hne : q ≠ p) :
    z^(Local.symbol p a b).val = χ (p:ZMod q) := by
  let w := omegaRoot h3
  have hw : IsPrimitiveRoot w 3 := Local.primitive h3
  have hr := jacobi_ratio h3 hne (mapped_cube hw hχ) (mapped_nontrivial hw hχ hnt)
  rw [conjugate hw hχ,jacobiSum_ringHomComp,jacobiSum_ringHomComp,he,map_add,map_add,
    map_mul,map_mul,reduce_z,reduce_z,MulChar.ringHomComp_apply] at hr
  simp only [map_intCast] at hr
  have hc : IsCoprime (norm a b) (p:ℤ) := by
    rw [norm_sum hχ hnt he]
    exact prime_coprime hq.out fun hd ↦ hne ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp
      (by exact_mod_cast hd))
  have hz : (p:ZMod q) ≠ 0 := fun h ↦ hne
    ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  obtain ⟨k,hk,hk'⟩ := MulChar.exists_apply_eq_pow hχ primitive hz
  have hwp : w^p = basis p w := by
    rw [← pow_mod_orderOf w p,← hw.eq_orderOf]
    unfold basis
    rcases three_cases h3 with h|h
    · rw [if_pos h,h,pow_one]
    · rw [if_neg (by omega),h]
  rw [hk',map_pow,reduce_z,← pow_mul,mul_comm k p,pow_mul,hwp] at hr
  have hv := (basis_primitive p hw).pow_inj (ZMod.val_lt (Local.symbol p a b)) hk
    ((spec h3 hc).trans hr)
  rw [hv,hk']

private theorem z_add (a b : ZMod 3) : z^(a+b).val = z^a.val * z^b.val := by
  rw [ZMod.val_add,← pow_add]
  simpa only [← primitive.eq_orderOf] using pow_mod_orderOf z (a.val+b.val)

private theorem z_inj {a b : ZMod 3} : z^a.val = z^b.val ↔ a=b := by
  exact ⟨fun h ↦ ZMod.val_injective 3 (primitive.pow_inj a.val_lt b.val_lt h),
    fun h ↦ by rw [h]⟩

private theorem list_value (hχ : χ^3=1) (hnt : χ ≠ 1)
    (he : jacobiSum χ χ = a+z*b) (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p)
    (h3 : IsCoprime 3 (l.prod:ℤ)) (hc : IsCoprime (q:ℤ) (l.prod:ℤ)) :
    z^(jacobi l.prod a b).val = χ (l.prod:ZMod q) := by
  induction l with
  | nil => simp [jacobi]
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    have : Fact p.Prime := ⟨hp⟩
    rw [List.prod_cons,Nat.cast_mul] at h3 hc ⊢
    obtain ⟨h1,h2⟩ := IsCoprime.mul_right_iff.mp h3
    obtain ⟨h4,h5⟩ := IsCoprime.mul_right_iff.mp hc
    have hne : q ≠ p := by
      intro h
      rw [← h] at h4
      exact (Nat.prime_iff_prime_int.mp hq.out).not_isUnit (h4.isUnit_of_dvd (dvd_refl _))
    rw [jacobi_product h1 h2,jacobi_prime hp,z_add,
      prime_value hχ hnt he (factor_ne_three h1 (dvd_refl _)) hne,
      ih (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)) h2 h5,Nat.cast_mul,map_mul]

theorem value (hχ : χ^3=1) (hnt : χ ≠ 1)
    (he : jacobiSum χ χ = a+z*b) (h3 : IsCoprime 3 n) (hc : IsCoprime (q:ℤ) n) :
    z^(jacobi n a b).val = χ (n:ZMod q) := by
  have hneg : χ (-1) = 1 := by
    have ht : χ (-1)^3=1 := by
      rw [← MulChar.pow_apply' _ (by decide : (3:ℕ) ≠ 0),hχ,MulChar.one_apply (isUnit_neg_one)]
    rwa [← map_pow,show (-1:ZMod q)^3= -1 by ring] at ht
  have hh : ∀ x : ℤ, IsCoprime x n → IsCoprime x (n.natAbs.primeFactorsList.prod:ℤ) := by
    intro x h
    rw [Nat.prod_primeFactorsList (Int.natAbs_ne_zero.mpr (nz3 h3)),Int.natCast_natAbs]
    exact h.abs_right
  have ht := list_value hχ hnt he _ (fun _ h ↦ Nat.prime_of_mem_primeFactorsList h)
    (hh _ h3) (hh _ hc)
  rw [Nat.prod_primeFactorsList (Int.natAbs_ne_zero.mpr (nz3 h3))] at ht
  have hx : jacobi (n.natAbs:ℤ) a b = jacobi n a b := by simp only [jacobi, Int.natAbs_natCast]
  rw [hx] at ht
  rw [ht,← Int.cast_natCast (R:=ZMod q),Int.natCast_natAbs]
  rcases le_or_gt 0 n with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h,Int.cast_neg,← neg_one_mul (n:ZMod q),map_mul,hneg,one_mul]

theorem period_sum (hχ : χ^3=1) (hnt : χ ≠ 1) (he : jacobiSum χ χ = a+z*b)
    (hn : IsCoprime 3 n) (hm : IsCoprime 3 m) (hc : IsCoprime (q:ℤ) n)
    (hd : IsCoprime (q:ℤ) m) (heq : (q:ℤ) ∣ n-m) :
    jacobi n a b = jacobi m a b := by
  have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr heq
  rw [Int.cast_sub,sub_eq_zero] at ht
  rw [← z_inj,value hχ hnt he hn hc,value hχ hnt he hm hd,ht]

end Level23.Eisenstein.Integral
