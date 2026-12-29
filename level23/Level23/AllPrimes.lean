module
public import Level23.PrimeReciprocity

/-! Cubic reciprocity for primary numerators and rational denominators.
Application to the weight-one eta product of level 23. -/
@[expose] public section
namespace Level23.Eisenstein

variable {a b u v n m : ℤ} {q : ℕ} [hq : Fact q.Prime]

theorem jacobi_conjugate (hn : IsCoprime 3 n) (hc : IsCoprime (norm u v) n) :
    jacobi n (u-v) (-v) = -jacobi n u v := by
  have hd : IsCoprime (norm (u-v) (-v)) n := by
    rwa [show norm (u-v) (-v) = norm u v by unfold norm; ring]
  have h := jacobi_mul hn hd hc
  rw [show (u-v)*v+(-v)*u-(-v)*v = 0 by ring,jacobi_rational hn (dvd_zero _)] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem same_factor (hab : norm a b = q) (huv : norm u v = q)
    (hb : (3:ℤ) ∣ b) (hv : (3:ℤ) ∣ v) (h3 : q ≠ 3)
    (hdiv : (q:ℤ) ∣ b*u-a*v)
    (hn : IsCoprime 3 n) (hc : IsCoprime (q:ℤ) n) :
    jacobi n a b = jacobi n u v := by
  obtain ⟨c,d,ha,hb',hd⟩ := division huv hb hv h3 hdiv
  rw [ha,hb',norm_mul,huv] at hab
  have hnq : (q:ℤ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  have he : norm c d = 1 := mul_left_cancel₀ hnq (hab.trans (mul_one _).symm)
  have hz : d = 0 := by
    obtain ⟨k,hk⟩ := hd
    by_contra ht
    have hh : k ≠ 0 := by omega
    unfold norm at he
    nlinarith [sq_nonneg (2*c-d),sq_pos_of_ne_zero hh,congrArg (fun x : ℤ ↦ x^2) hk]
  have hcn : IsCoprime (norm c d) n := by rw [he]; exact isCoprime_one_left
  rw [← huv] at hc
  rw [ha,hb',jacobi_mul hn hc hcn,jacobi_rational hn (show n ∣ d by rw [hz]; simp),add_zero]

theorem prime_periodicity : PrimePeriodicity := by
  intro a b hb ha hp n m hn hm hcn hcm heq
  let q := (norm a b).toNat
  have hq : q.Prime := hp
  have : Fact q.Prime := ⟨hq⟩
  have hab : norm a b = q := (Int.toNat_of_nonneg (norm_pos ha b).le).symm
  rw [hab] at hcn hcm heq
  have h3 : q ≠ 3 := by
    intro ht
    exact primary_prime_to_three ha hb (by rw [hab,ht]; norm_num)
  have hd : 3 ∣ q-1 := by
    have hn' := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hb
    have hh : ((3:ℕ):ℤ) ∣ norm a b - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      unfold norm; push_cast
      rw [hz]
      exact (by decide : ∀ x : ZMod 3, x ≠ 0 → x^2-x*0+0^2-1=0) _ hn'
    rw [hab] at hh
    have := hq.one_lt
    omega
  obtain ⟨χ,hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod q) (by rwa [ZMod.card]) Integral.primitive
  have hχ3 : χ^3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hχ)
  have hnt : χ ≠ 1 := by intro h; rw [h,orderOf_one] at hχ; omega
  obtain ⟨u,v,hj,hv,_⟩ := Integral.primary hχ3 hd
  have huv := Integral.norm_sum hχ3 hnt hj
  have hr := Integral.period_sum hχ3 hnt hj hn hm hcn hcm heq
  have hh : (q:ℤ) ∣ (b*u-a*v)*(b*(u-v)+a*v) := by
    rw [show (b*u-a*v)*(b*(u-v)+a*v)=b^2*norm u v-v^2*norm a b by unfold norm; ring,hab,huv]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
  rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hh with h|h
  · rw [same_factor hab huv hb hv h3 h hn hcn,same_factor hab huv hb hv h3 h hm hcm,hr]
  · have hc : norm (u-v) (-v) = q := by rw [← huv]; unfold norm; ring
    have hd' : (q:ℤ) ∣ b*(u-v)-a*(-v) := by simpa using h
    have hv' := dvd_neg.mpr hv
    rw [same_factor hab hc hb hv' h3 hd' hn hcn,same_factor hab hc hb hv' h3 hd' hm hcm,
      jacobi_conjugate hn (by rwa [huv]),jacobi_conjugate hm (by rwa [huv]),hr]

theorem periodicity : Periodicity := periodicity_of_prime prime_periodicity

theorem transfer : Transfer := transfer_of_laws (lawsOfPeriodicity periodicity)

end Level23.Eisenstein

/-- At every prime, the coefficient of η(z)η(23z) equals the number
of distinct roots of X³−X−1 modulo that prime, minus one. -/
theorem Level23.all_primes (p : ℕ) [Fact p.Prime] :
    Level23.e p = (Level23.rootCount p : ℤ)-1 :=
  Level23.via_transfer Level23.Eisenstein.transfer p
