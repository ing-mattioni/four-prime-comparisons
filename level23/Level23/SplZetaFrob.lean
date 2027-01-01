module
public import Level23.GeoZetaFinish

/-! The exact order of an arithmetic Frobenius lift in an unramified
number field, and the number of primes in a six-dimensional Galois field. -/
@[expose] public section
open NumberField Ideal Polynomial
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section

attribute [local instance] Ideal.Quotient.field

theorem frob_order {K : Type} [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {g : Gal(K/ℚ)}
    (hg : IsArithFrobAt ℤ g Q) (h : Q.inertia Gal(K/ℚ) = ⊥) :
    orderOf g = Q.inertiaDeg ℤ := by
  let k := (𝓞 K) ⧸ Q
  let _ : Finite k := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.IsMaximal.ne_bot_of_isIntegral_int Q)
  let _ := Fintype.ofFinite k
  let r : 𝓞 K →+* k := Ideal.Quotient.mk Q
  have hc : Fintype.card k = p ^ Q.inertiaDeg ℤ := by
    rw [← Nat.card_eq_fintype_card]
    exact (Ideal.pow_inertiaDeg p Q).symm
  have act (n : ℕ) (u : 𝓞 K) : r (g^n • u) = (r u)^(p^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, pow_succ, pow_mul]
      exact (frob_reduction p Q hg _).trans (congrArg (· ^ p) ih)
  apply (orderOf_eq_iff (Q.inertiaDeg_pos ℤ)).mpr
  constructor
  · rw [← Subgroup.mem_bot,← h]
    intro u
    change g ^ (Q.inertiaDeg ℤ) • u - u ∈ Q
    rw [← Ideal.Quotient.eq]
    exact (act _ u).trans (by rw [← hc]; exact FiniteField.pow_card _)
  · intro n hn hpos he
    have hu : ∀ x : kˣ, x^(p^n-1) = 1 := by
      intro x
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      apply mul_right_cancel₀ x.ne_zero
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos),one_mul]
      obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (x : k)
      change r u = _ at hu
      rw [← hu,← act,he,one_smul]
    have hd := (FiniteField.forall_pow_eq_one_iff k (p^n-1)).mp hu
    rw [hc] at hd
    have hlt : 1 < p^n := one_lt_pow₀ hp.out.one_lt hpos.ne'
    have hle := Nat.le_of_dvd (show 0 < p^n-1 by omega) hd
    have := Nat.pow_lt_pow_right hp.out.one_lt hn
    omega

variable (m : Parameter) (p : ℕ) [hp : Fact p.Prime]
    (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]

theorem prime_count :
    (IdealSieve.above (L m) p).card * Nat.card (Q.inertia Gal(L m/ℚ)) *
      Q.inertiaDeg ℤ = 6 := by
  let P := Ideal.span {(p : ℤ)}
  have : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have he : (↑(IdealSieve.above (L m) p) : Set (Ideal (𝓞 (L m)))) =
      P.primesOver (𝓞 (L m)) := Set.ext fun _ => IdealSieve.mem_above
  rw [← Set.ncard_coe_finset,he,
    Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(L m/ℚ)) P Q,
    IsGalois.card_aut_eq_finrank,degree]

theorem prime_product :
    (∏ I ∈ IdealSieve.above (L m) p, (1 - X ^ I.inertiaDeg ℤ : ℤ[X])) =
      (1 - X ^ Q.inertiaDeg ℤ) ^ (IdealSieve.above (L m) p).card := by
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro I hi
  obtain ⟨hI,hp'⟩ := IdealSieve.mem_above.mp hi
  have := Int.ideal_span_isMaximal_of_prime p
  rw [← Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) I Gal(L m/ℚ),
    Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) Q Gal(L m/ℚ)]

end
end Level23.Artin.CubicFamily.Split
