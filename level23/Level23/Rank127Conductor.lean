module
public import Level23.CellArtTheorem

/-! Conductors in every Artin rank, without integrality as an extra assumption.
For each nonidentity automorphism a single integral test element bounds all
rational primes at which that automorphism can belong to inertia. -/
@[expose] public section
open NumberField Module Filter Level23.Artin
open scoped Classical nonZeroDivisors
namespace Level23.LineB.Rank127
noncomputable section

open Corner Tate
local notation "Qbar" => AlgebraicClosure ℚ

variable (F : Type) [Field F] [NumberField F]

theorem inertia_eventually :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ Q : Ideal (𝓞 F),
      Q.LiesOver (Ideal.span {(p.val : ℤ)}) → Q.inertia Gal(F/ℚ) = ⊥ := by
  suffices hh : ∀ᶠ p : Nat.Primes in cofinite, ∀ g : Gal(F/ℚ),
      ∀ Q : Ideal (𝓞 F), Q.LiesOver (Ideal.span {(p.val : ℤ)}) →
        g ∈ Q.inertia Gal(F/ℚ) → g = 1 from
    hh.mono fun _ h Q hQ => bot_unique fun g hg => Subgroup.mem_bot.mpr (h g Q hQ hg)
  apply eventually_all.mpr
  intro g
  by_cases hg : g = 1
  · exact Eventually.of_forall fun _ _ _ _ => hg
  have he : ∃ x : 𝓞 F, g • x ≠ x := by
    by_contra! h
    apply hg
    have hg' : g.toRingHom = RingHom.id F := by
      apply IsLocalization.ringHom_ext (𝓞 F)⁰
      ext x
      exact congrArg (algebraMap (𝓞 F) F) (h x)
    exact AlgEquiv.ext fun x => DFunLike.congr_fun hg' x
  obtain ⟨x,hx⟩ := he
  let I := Ideal.span {g • x - x}
  have hn : Ideal.absNorm I ≠ 0 := by
    rwa [Ne,Ideal.absNorm_eq_zero_iff,Ideal.span_singleton_eq_bot,sub_eq_zero]
  have hb : ∀ᶠ p : Nat.Primes in cofinite, ¬p.val ≤ Ideal.absNorm I := by
    rw [eventually_cofinite]
    exact ((Set.finite_le_nat _).preimage Subtype.val_injective.injOn).subset
      fun _ h => not_not.mp h
  filter_upwards [hb] with p hp
  intro Q hQ hm
  have hle : I ≤ Q := (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_inertia.mp hm x)
  have hn' := hle (Ideal.absNorm_mem I)
  have hd : (p.val : ℤ) ∣ (Ideal.absNorm I : ℤ) := by
    rw [← Ideal.mem_span_singleton]
    apply (Ideal.mem_of_liesOver Q _ _).mpr
    rwa [map_natCast]
  exact (hp (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Int.natCast_dvd_natCast.mp hd))).elim

variable [IsGalois ℚ F]
  {Y k : Type} [Field k]
  [Fintype Y] [DecidableEq Y] {σ : Gal(F/ℚ) →* Equiv.Perm Y}
  (P : Piece σ k)

theorem at_one_prime (p : Nat.Primes) :
    ∃! q : ℚ, ∀ Q : Ideal (𝓞 F), Q.IsMaximal →
      Q.LiesOver (Ideal.span {(p.val : ℤ)}) → P.exponent Q = q := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨W,hW,hw,_⟩ := exists_prime_frob (K := F) p.val
  refine ⟨P.exponent W,?_,fun q hq => (hq W hW hw).symm⟩
  intro Q hQ hq
  exact P.exponent_independent Q (Ideal.span {(p.val : ℤ)}) W

def valuation (p : Nat.Primes) : ℚ :=
  (at_one_prime F P p).choose

theorem valuation_at (p : Nat.Primes) (Q : Ideal (𝓞 F))
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p.val : ℤ)})] :
    P.exponent Q = valuation F P p := (at_one_prime F P p).choose_spec.1 Q ‹_› ‹_›

theorem valuation_finite : (Function.support (valuation F P)).Finite := by
  apply (eventually_cofinite.mp (inertia_eventually F)).subset
  intro p h he
  let _ : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨Q,hQ,hq,_⟩ := exists_prime_frob (K := F) p.val
  have hb := he Q hq
  have he' (i : ℕ) : lowerRamification Q i = ⊥ := by
    have hi := lowerRamification_antitone Q (Nat.zero_le i)
    rw [lowerRamification_zero,hb] at hi
    exact bot_unique hi
  apply h
  rw [← valuation_at F P p Q]
  simp [Piece.exponent,Piece.swanTerm,hb,he',Piece.defect_bot]

def conductor (e : Nat.Primes → ℚ) : ℝ :=
  ∏ᶠ p : Nat.Primes, (p.val : ℝ) ^ (e p : ℝ)

theorem conductor_pos {e : Nat.Primes → ℚ} (h : (Function.support e).Finite) :
    0 < conductor e := by
  have hs : Function.mulSupport (fun p : Nat.Primes => (p.val : ℝ) ^ (e p : ℝ)) ⊆
      Function.support e := by
    intro p hp
    show e p ≠ 0
    intro hz
    apply hp
    simp [hz]
  rw [conductor,finprod_eq_prod_of_mulSupport_subset_of_finite _ hs h]
  exact Finset.prod_pos fun p _ => Real.rpow_pos_of_pos (by exact_mod_cast p.property.pos) _

theorem conductor_cast (e : Nat.Primes → ℚ) (N : ℕ) (hn : N ≠ 0)
    (he : ∀ p : Nat.Primes, e p = (N.factorization p.val : ℚ)) :
    conductor e = N := by
  let s : Finset Nat.Primes := N.primeFactors.subtype Nat.Prime
  have hs : Function.mulSupport (fun p : Nat.Primes => (p.val : ℝ) ^ (e p : ℝ)) ⊆ s := by
    intro p hp
    change p ∈ N.primeFactors.subtype Nat.Prime
    apply Finset.mem_subtype.mpr
    rw [Nat.mem_primeFactors]
    refine ⟨p.property,?_,hn⟩
    by_contra hd
    apply hp
    simp [he,Nat.factorization_eq_zero_of_not_dvd hd]
  rw [conductor,finprod_eq_prod_of_mulSupport_subset _ hs]
  calc
    _ = ∏ p ∈ N.primeFactors, (p : ℝ) ^ N.factorization p := by
      refine Finset.prod_bij (fun p _ => p.val)
        (fun _ hp => Finset.mem_subtype.mp hp)
        (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
      · intro p hp
        exact ⟨⟨p,(Nat.mem_primeFactors.mp hp).1⟩, Finset.mem_subtype.mpr hp,rfl⟩
      intro p _
      simp [he]
    _ = N := by exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm

variable [NumberField k]
theorem conductor_of_artin (u : k →+* ℂ) {N : ℕ}
    (h : IsArtinConductor (P.extend u).rep N) : conductor (valuation F P) = N := by
  apply conductor_cast _ N h.1
  intro p
  let _ : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨Q,hQ,hq,_⟩ := exists_prime_frob (K := F) p.val
  exact (valuation_at F P p Q).symm.trans (((P.conductor_iff u N).mp h).2 p.val Q).symm


variable [Algebra F Qbar]

theorem valuation_twist (p : Nat.Primes) (j ℓ : ℕ) [Fact ℓ.Prime]
    (hne : p.val ≠ ℓ) (ι : k →+* AlgebraicClosure ℚ_[ℓ]) (Q : Ideal (𝓞 Qbar))
    [Q.IsPrime] [Q.LiesOver (Ideal.span {(p.val : ℤ)})] :
    swanAt F (adic F P j ℓ ι) Q = P.swanTerm (Q.under (𝓞 F)) ∧
    exponentAt F (adic F P j ℓ ι) Q = valuation F P p := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have : (Q.under (𝓞 F)).IsMaximal := maximal_under F Q p.val
  have : (Q.under (𝓞 F)).LiesOver (Ideal.span {(p.val : ℤ)}) :=
    Ideal.LiesOver.tower_bot Q _ _
  exact ⟨swan_twist F Q ℓ j (padicMap ℓ) P ι hne,
    (exponent_twist F Q ℓ j (padicMap ℓ) P ι hne).trans (valuation_at F P p _)⟩

end
end Level23.LineB.Rank127
