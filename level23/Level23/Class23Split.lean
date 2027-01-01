module
public import Level23.Class23Prime
public import Level23.Euler

/-! The three decomposition types for rational primes in the discriminant field. -/
@[expose] public section
open NumberField Ideal OMA.P_mo_398280_R1_H4
open scoped nonZeroDivisors Classical
namespace Level23.Artin.CubicInduction
noncomputable section

private def evalCoord {p : ℕ} (u : ZMod p) (x : 𝓞 D) : ZMod p :=
  (basis.repr x 0 : ZMod p) + (basis.repr x 1 : ZMod p) * u

private theorem evalCoord_apply {p : ℕ} (u : ZMod p) (a b : ℤ) :
    evalCoord u ((a : 𝓞 D) + b*w) = (a : ZMod p) + b*u := by
  have he (i : Fin 2) : basis i = w ^ i.val := by simp [basis]
  have hx : (a : 𝓞 D) + b*w = a • basis 0 + b • basis 1 := by simp [he, zsmul_eq_mul]
  rw [hx, evalCoord, map_add, map_smul, map_smul]
  simp

private def atRoot {p : ℕ} (u : ZMod p) (hu : u^2-u+6=0) : 𝓞 D →+* ZMod p where
  toFun := evalCoord u
  map_zero' := by simpa using evalCoord_apply u 0 0
  map_one' := by simpa using evalCoord_apply u 1 0
  map_add' x y := by
    obtain ⟨a,b,rfl⟩ := coords x
    obtain ⟨c,d,rfl⟩ := coords y
    rw [show (a : 𝓞 D) + b*w + (c+d*w) = ↑(a+c) + ↑(b+d)*w by push_cast; ring,
      evalCoord_apply, evalCoord_apply, evalCoord_apply]
    push_cast; ring
  map_mul' x y := by
    obtain ⟨a,b,rfl⟩ := coords x
    obtain ⟨c,d,rfl⟩ := coords y
    rw [show ((a : 𝓞 D) + b*w) * (c+d*w) = ↑(a*c-6*b*d) + ↑(a*d+b*c+b*d)*w by
      push_cast; linear_combination (b : 𝓞 D)*d*w_eq,
      evalCoord_apply, evalCoord_apply, evalCoord_apply]
    push_cast
    linear_combination -(b : ZMod p)*d*hu

private theorem atRoot_w {p : ℕ} (u : ZMod p) (hu : u^2-u+6=0) : atRoot u hu w = u := by
  change evalCoord u w = u
  simpa using evalCoord_apply u 0 1

private theorem atRoot_norm {p : ℕ} [Fact p.Prime] (u : ZMod p) (hu : u^2-u+6=0) :
    absNorm (RingHom.ker (atRoot u hu)) = p := by
  have hs : Function.Surjective (atRoot u hu) := fun x ↦ ⟨↑x.val, by simp⟩
  change Nat.card (𝓞 D ⧸ RingHom.ker (atRoot u hu)) = p
  rw [Nat.card_congr ((atRoot u hu).quotientKerEquivOfSurjective hs).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

private theorem atRoot_ne {p : ℕ} [Fact p.Prime] (u v : ZMod p) (hu : u^2-u+6=0)
    (hv : v^2-v+6=0) (hne : u ≠ v) : RingHom.ker (atRoot u hu) ≠ RingHom.ker (atRoot v hv) := by
  intro h
  have he : w - u.val ∈ RingHom.ker (atRoot u hu) := by simp [RingHom.mem_ker, atRoot_w]
  rw [h] at he
  simp [RingHom.mem_ker, atRoot_w, sub_eq_zero] at he
  exact hne he.symm

private theorem two_roots (p : ℕ) [hp : Fact p.Prime] (hn : p ≠ 23)
    (hs : IsSquare (-23 : ZMod p)) :
    ∃ u v : ZMod p, u^2-u+6=0 ∧ v^2-v+6=0 ∧ u ≠ v := by
  by_cases h2 : p = 2
  · subst p
    have h6 : (6 : ZMod 2) = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff 6 2).mpr (by decide)
    exact ⟨0,1,by norm_num; exact h6, by norm_num; exact h6, by norm_num⟩
  have ha : (2 : ZMod p) ≠ 0 := by
    have := mt (Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 2)).mp h2
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp this
  have hb : (23 : ZMod p) ≠ 0 := by
    have := mt (Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 23)).mp hn
    simpa using mt (ZMod.natCast_eq_zero_iff 23 p).mp this
  obtain ⟨x, hx⟩ := hs
  refine ⟨(1+x)/2, (1-x)/2, ?_, ?_, ?_⟩
  · field_simp
    linear_combination -hx
  · field_simp
    linear_combination -hx
  · intro h
    have he := (div_left_inj' ha).mp h
    have hz : x = 0 := (mul_eq_zero.mp (show 2*x=0 by linear_combination he)).resolve_left ha
    rw [hz, zero_mul] at hx
    exact hb (neg_eq_zero.mp hx)

theorem square_of_norm_prime {p : ℕ} [hp : Fact p.Prime] (I : Ideal (𝓞 D))
    (h : I.absNorm = p) : IsSquare (-23 : ZMod p) := by
  have := (Ideal.absNorm_ne_zero_iff I).mp (h.symm ▸ hp.out.ne_zero)
  let _ := Fintype.ofFinite (𝓞 D ⧸ I)
  have hc : Fintype.card (𝓞 D ⧸ I) = p := by
    rw [← Nat.card_eq_fintype_card]
    exact h
  let f := (ZMod.ringEquivOfPrime _ hp.out hc).symm.toRingHom.comp (Ideal.Quotient.mk I)
  have he := congrArg f w_eq
  simp only [map_add, map_sub, map_pow, map_ofNat, map_zero] at he
  exact ⟨2*f w-1, by linear_combination -4*he⟩

private theorem norm_span_p (p : ℕ) : absNorm (Ideal.span {(p : 𝓞 D)}) = p^2 := by
  rw [absNorm_span_natCast, RingOfIntegers.rank, degree_D]

private theorem inert_span {p : ℕ} [hp : Fact p.Prime] (hs : ¬IsSquare (-23 : ZMod p)) :
    (Ideal.span {(p : 𝓞 D)}).IsPrime := by
  apply isPrime_of_prime
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  apply irreducible_iff.mpr
  refine ⟨?_, ?_⟩
  · rw [Ideal.isUnit_iff, ← absNorm_eq_one_iff, norm_span_p]
    exact (one_lt_pow₀ hp.out.one_lt (by decide : (2:ℕ) ≠ 0)).ne'
  · intro I J h
    have he := congrArg Ideal.absNorm h
    rw [norm_span_p, map_mul] at he
    obtain ⟨k,hk,hk'⟩ := (Nat.dvd_prime_pow hp.out).mp (show absNorm I ∣ p^2 from ⟨_,he⟩)
    simp only [Ideal.isUnit_iff, ← absNorm_eq_one_iff]
    interval_cases k
    · exact .inl (by simpa using hk')
    · exact (hs (square_of_norm_prime I (by simpa using hk'))).elim
    · rw [hk'] at he
      exact .inr (Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos 2)
        (he.symm.trans (mul_one _).symm))

private theorem sq23 : (2*w-1)^2 = -23 := by linear_combination 4*w_eq

theorem splitting23 (p : ℕ) [hp : Fact p.Prime] :
    (chi23Val p = -1 ∧ ∃ I : (Ideal (𝓞 D))⁰, I.val.IsPrime ∧ I.val.absNorm = p^2 ∧
      I.val = Ideal.span {(p : 𝓞 D)}) ∨
    (p = 23 ∧ ∃ I : (Ideal (𝓞 D))⁰, I.val.IsPrime ∧ I.val.absNorm = p ∧
      I.val^2 = Ideal.span {(p : 𝓞 D)}) ∨
    (chi23Val p = 1 ∧ ∃ I J : (Ideal (𝓞 D))⁰, I ≠ J ∧ I.val.IsPrime ∧ J.val.IsPrime ∧
      I.val.absNorm = p ∧ J.val.absNorm = p ∧ I.val * J.val = Ideal.span {(p : 𝓞 D)}) := by
  have good (I : Ideal (𝓞 D)) (h : I.absNorm = p) : I.IsPrime := by
    exact isPrime_of_irreducible_absNorm (Nat.prime_iff.mp (h.symm ▸ hp.out)).irreducible
  have nz (I : Ideal (𝓞 D)) (h : I.absNorm = p) : I ∈ (Ideal (𝓞 D))⁰ :=
    absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (h.symm ▸ hp.out.ne_zero)
  by_cases hn : p = 23
  · subst p
    have hr : absNorm (Ideal.span {2*w-1}) = 23 := by
      have h := norm_formula (-1) 2
      rw [absNorm_span_singleton, show 2*w-1 = ((↑(-1:ℤ) : 𝓞 D) + ↑(2:ℤ)*w) by push_cast; ring, h]
      norm_num
    refine .inr (.inl ⟨rfl,⟨_,nz _ hr⟩,good _ hr,hr,?_⟩)
    change Ideal.span {2*w-1} ^ 2 = _
    rw [sq, span_singleton_mul_span_singleton, ← sq, sq23]
    simp
  rw [character_iff hn]
  by_cases hs : IsSquare (-23 : ZMod p)
  · obtain ⟨u,v,hu,hv,he⟩ := two_roots p hn hs
    let I := RingHom.ker (atRoot u hu)
    let J := RingHom.ker (atRoot v hv)
    have hI : I.absNorm = p := atRoot_norm u hu
    have hJ : J.absNorm = p := atRoot_norm v hv
    have hne : I ≠ J := atRoot_ne u v hu hv he
    refine .inr (.inr ⟨by simp [hs],⟨I,nz _ hI⟩,⟨J,nz _ hJ⟩, fun h ↦ hne (congrArg Subtype.val h),
      good I hI, good J hJ,hI,hJ,?_⟩)
    have hm : I.IsMaximal := (good I hI).isMaximal (nonZeroDivisors.coe_ne_zero ⟨I,nz _ hI⟩)
    have hm' : J.IsMaximal := (good J hJ).isMaximal (nonZeroDivisors.coe_ne_zero ⟨J,nz _ hJ⟩)
    have hle : Ideal.span {(p : 𝓞 D)} ≤ I * J := by
      rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_of_isMaximal hne)]
      exact le_inf (hI ▸ Ideal.span_singleton_absNorm_le I) (hJ ▸ Ideal.span_singleton_absNorm_le J)
    obtain ⟨U, hU⟩ := Ideal.dvd_iff_le.mpr hle
    have h' := congrArg Ideal.absNorm hU
    rw [norm_span_p, map_mul, map_mul, hI, hJ, ← sq] at h'
    have h1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos 2) (h'.symm.trans (mul_one _).symm)
    rw [absNorm_eq_one_iff.mp h1, Ideal.mul_top] at hU
    exact hU.symm
  · exact .inl ⟨by simp [hs],⟨_,absNorm_pos_iff_mem_nonZeroDivisors.mp
      ((norm_span_p p).symm ▸ pow_pos hp.out.pos 2)⟩, inert_span hs, norm_span_p p, rfl⟩

end
end Level23.Artin.CubicInduction
