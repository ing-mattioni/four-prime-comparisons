module
public import Level23.FamGeomField
public import Level23.FamArithmetic
public import Level23.FamLocalFrob
public import Level23.FamLocalSplit

/-! A degree-one prime in a subfield of a normal number field is detected
by restriction of Frobenius, even at primes dividing the index of the
power order. The test only needs trivial absolute inertia. -/
@[expose] public section
open NumberField Ideal Polynomial
open scoped Classical
namespace Level23.Artin.CubicFamily.Prime
noncomputable section

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois ℚ K]

theorem lift_prime (K : Type) [Field K] [NumberField K] [Algebra F K]
    (p : ℕ) [Fact p.Prime] {I : Ideal (𝓞 F)} (hi : I ∈ IdealSieve.above F p) :
    ∃ Q : Ideal (𝓞 K), Q.IsMaximal ∧ Q.LiesOver I ∧
      Q.LiesOver (Ideal.span {(p : ℤ)}) := by
  obtain ⟨hI,hP⟩ := IdealSieve.mem_above.mp hi
  obtain ⟨⟨Q,hQ,hq⟩⟩ := I.nonempty_primesOver (S := 𝓞 K)
  exact ⟨Q,hQ.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot
    (IdealSieve.data_of_mem hi).1.ne_zero Q),hq,Ideal.LiesOver.trans Q I _⟩

omit [NumberField K] [IsGalois ℚ K] in
theorem under_above (F : Type) [Field F] [NumberField F] [Algebra F K]
    (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    Q.under (𝓞 F) ∈ IdealSieve.above F p := by
  rw [IdealSieve.mem_above]
  exact ⟨inferInstance, Ideal.LiesOver.tower_bot Q _ _⟩

variable (p : ℕ) [hp : Fact p.Prime] {I : Ideal (𝓞 F)}
  (hi : I ∈ IdealSieve.above F p)
  (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Q.LiesOver I]
  [Q.LiesOver (Ideal.span {(p : ℤ)})] {g : Gal(K/ℚ)}

include hi in
theorem fixes_of_degree_one (h : Q.inertia Gal(K/ℚ) = ⊥) (hg : IsArithFrobAt ℤ g Q)
    (hf : I.inertiaDeg ℤ = 1) : ∀ x : F, g (algebraMap F K x) = algebraMap F K x := by
  have : IsGalois F K := IsGalois.tower_top_of_isGalois ℚ F K
  have : Finite ((𝓞 K) ⧸ Q) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.IsMaximal.ne_bot_of_isIntegral_int Q)
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) Gal(K/F) Q
  have hs : IsArithFrobAt ℤ (σ.restrictScalars ℚ) Q := by
    have hn : Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) = p := by
      rw [← Q.over_def I]
      change I.absNorm = p
      rw [(IdealSieve.data_of_mem hi).2.2,hf,pow_one]
    intro x
    have hx := hσ x
    rw [hn] at hx
    rw [← Q.over_def (Ideal.span {(p : ℤ)}),Int.card_ideal_quot]
    exact hx
  have he := IsArithFrobAt.mul_inv_mem_inertia hg hs
  rw [h,Subgroup.mem_bot,mul_inv_eq_one] at he
  rw [he]
  exact σ.commutes

attribute [local instance] Ideal.Quotient.field

include hi in
omit [IsGalois ℚ K] [Q.IsMaximal] in
theorem degree_one_of_fixes (hg : IsArithFrobAt ℤ g Q)
    (h : ∀ x : F, g (algebraMap F K x) = algebraMap F K x) : I.inertiaDeg ℤ = 1 := by
  have := Int.ideal_span_isMaximal_of_prime p
  have : I.IsMaximal := Ideal.primesOver.isMaximal ⟨I,IdealSieve.mem_above.mp hi⟩
  have : I.LiesOver (Ideal.span {(p : ℤ)}) := (IdealSieve.mem_above.mp hi).2
  let k := (𝓞 F) ⧸ I
  let _ := char_residue p I
  let j : ZMod p →+* k := ZMod.castHom (m := p) dvd_rfl k
  have sur : Function.Surjective j := by
    intro x
    change x ∈ j.fieldRange
    rw [ZMod.fieldRange_castHom_eq_bot p, Subfield.mem_bot_iff_pow_eq_self k p]
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_of_liesOver Q I, map_sub, map_pow]
    let t := algebraMap (𝓞 F) (𝓞 K) u
    have ht : g • t = t := by
      apply Subtype.ext
      exact h u.val
    have he := frob_reduction p Q hg t
    rw [ht, ← map_pow, eq_comm, Ideal.Quotient.eq] at he
    exact he
  have he : I.absNorm = p :=
    (Nat.card_congr (Equiv.ofBijective j ⟨j.injective,sur⟩)).symm.trans
      (by rw [Nat.card_eq_fintype_card,ZMod.card])
  rw [(IdealSieve.data_of_mem hi).2.2] at he
  exact Nat.pow_right_injective hp.out.one_lt (he.trans (pow_one _).symm)

theorem ramification_mul :
    I.ramificationIdx ℤ * Nat.card (Q.inertia Gal(K/F)) =
      Nat.card (Q.inertia Gal(K/ℚ)) := by
  have : IsGalois F K := IsGalois.tower_top_of_isGalois ℚ F K
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(K/ℚ)) (Q.under ℤ),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ Q Gal(K/ℚ),
    Ideal.ramificationIdx_tower I Q,
    Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(K/F)) (Q.under (𝓞 F)),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ Q Gal(K/F)]

theorem unramified_below (h : Q.inertia Gal(K/ℚ) = ⊥) : I.ramificationIdx ℤ = 1 := by
  have he := ramification_mul (I := I) Q
  rw [h,Subgroup.card_bot] at he
  exact Nat.eq_one_of_dvd_one ⟨_,he.symm⟩

theorem ramified_below (h : Nat.card (Q.inertia Gal(K/ℚ)) = 2)
    (ht : g ∈ Q.inertia Gal(K/ℚ)) {x : F} (hx : g (algebraMap F K x) ≠ algebraMap F K x) :
    I.ramificationIdx ℤ = 2 := by
  have hb : Q.inertia Gal(K/F) = ⊥ := by
    obtain ⟨s,hs,hu⟩ := (Nat.card_eq_two_iff' (1 : Q.inertia Gal(K/ℚ))).mp h
    have hg : (⟨g,ht⟩ : Q.inertia Gal(K/ℚ)) = s :=
      hu _ fun e => hx (by rw [show g = 1 from congrArg Subtype.val e]; rfl)
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    by_contra hn
    have hσ' : σ.restrictScalars ℚ ∈ Q.inertia Gal(K/ℚ) := fun y => hσ y
    have he : (⟨σ.restrictScalars ℚ,hσ'⟩ : Q.inertia Gal(K/ℚ)) = s := by
      apply hu
      intro he
      apply hn
      have hh : σ.restrictScalars ℚ = 1 := congrArg Subtype.val he
      exact AlgEquiv.ext fun y => DFunLike.congr_fun hh y
    have hge : g = σ.restrictScalars ℚ := congrArg Subtype.val (hg.trans he.symm)
    apply hx
    rw [hge]
    exact σ.commutes x
  have he := ramification_mul (I := I) Q
  rwa [hb, Subgroup.card_bot, mul_one, h] at he

end
end Level23.Artin.CubicFamily.Prime
