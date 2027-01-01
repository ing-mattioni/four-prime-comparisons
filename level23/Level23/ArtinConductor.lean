module
public import Level23.ArtinCompletion

/-!
# The Artin conductor of the standard representation of the cubic

We use lower numbering on the actual finite Galois quotient. At a prime
above 23 the inertia group has order two. If a nonidentity automorphism
acted trivially modulo the square of that prime, two distinct roots would
agree modulo the square. Their difference divides the Vandermonde product
δ, so -23 = δ² would belong to the fourth power of the prime, contradicting
the ramification index. Thus the whole positive filtration is trivial.

The definitions below use only the integral Galois action and fixed-space
dimensions. No conductor is read off from a functional equation.
-/

@[expose] public section

open NumberField Module
open scoped Classical

namespace Level23.Artin
noncomputable section

section Definitions

variable {L : Type*} [Field L] [NumberField L]
  {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Lower ramification group at index `i ≥ 0`, defined by congruence on
all algebraic integers. At index zero this is the inertia group. -/
def lowerRamification (Q : Ideal (𝓞 L)) (i : ℕ) : Subgroup Gal(L/ℚ) :=
  (Q ^ (i + 1)).inertia Gal(L/ℚ)

@[simp] theorem lowerRamification_zero (Q : Ideal (𝓞 L)) :
    lowerRamification Q 0 = Q.inertia Gal(L/ℚ) := by
  simp [lowerRamification]

theorem lowerRamification_antitone (Q : Ideal (𝓞 L)) : Antitone (lowerRamification Q) := by
  intro i j hij g hg
  exact Ideal.mem_inertia.mpr fun x ↦
    Ideal.pow_le_pow_right (Nat.succ_le_succ hij) (Ideal.mem_inertia.mp hg x)

/-- Defect in the dimension of the space fixed by a subgroup. -/
def fixedDefect (r : Representation ℂ Gal(L/ℚ) W) (H : Subgroup Gal(L/ℚ)) : ℕ :=
  finrank ℂ W - finrank ℂ (Representation.invariants (r.comp H.subtype))

@[simp] theorem fixedDefect_bot (r : Representation ℂ Gal(L/ℚ) W) :
    fixedDefect r ⊥ = 0 := by
  have ht : Representation.invariants (r.comp (⊥ : Subgroup Gal(L/ℚ)).subtype) = ⊤ := by
    apply top_unique
    intro x _
    rw [Representation.mem_invariants]
    rintro ⟨g, hg⟩
    change r g x = x
    rw [Subgroup.mem_bot.mp hg, map_one]
    rfl
  rw [fixedDefect, ht, finrank_top, Nat.sub_self]

/-- The Swan contribution, weighted by the ratio of ramification group
orders to inertia order. The index `j` here represents level `j+1`. -/
def swanExponent (r : Representation ℂ Gal(L/ℚ) W) (Q : Ideal (𝓞 L)) : ℚ :=
  ∑ᶠ j : ℕ, (Nat.card (lowerRamification Q (j+1)) : ℚ) /
    Nat.card (Q.inertia Gal(L/ℚ)) * fixedDefect r (lowerRamification Q (j+1))

/-- The lower-numbering formula for the local Artin exponent. -/
def artinExponent (r : Representation ℂ Gal(L/ℚ) W) (Q : Ideal (𝓞 L)) : ℚ :=
  fixedDefect r (Q.inertia Gal(L/ℚ)) + swanExponent r Q

/-- Specify the integer conductor by all its prime valuations. We request
eventual triviality explicitly to ensure the Swan sum is finite. -/
def IsArtinConductor [IsGalois ℚ L] [FiniteDimensional ℂ W]
    (r : Representation ℂ Gal(L/ℚ) W) (N : ℕ) : Prop :=
  N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})],
    (∃ i : ℕ, ∀ j ≥ i, lowerRamification Q j = ⊥) ∧
    (N.factorization p : ℚ) = artinExponent r Q

theorem swanExponent_of_tame (r : Representation ℂ Gal(L/ℚ) W) (Q : Ideal (𝓞 L))
    (h : lowerRamification Q 1 = ⊥) : swanExponent r Q = 0 := by
  have hb (j : ℕ) : lowerRamification Q (j+1) = ⊥ :=
    bot_unique ((lowerRamification_antitone Q (Nat.succ_pos j)).trans h.le)
  simp [swanExponent, hb]

theorem IsArtinConductor.unique [IsGalois ℚ L] [FiniteDimensional ℂ W]
    {r : Representation ℂ Gal(L/ℚ) W}
    {N M : ℕ} (h : IsArtinConductor r N) (h' : IsArtinConductor r M) : N = M := by
  apply Nat.factorization_inj h.1 h'.1
  ext p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨Q, hQ, hP, _⟩ := exists_prime_frob (K := L) p
    have e := (h.2 p Q).2.trans (h'.2 p Q).2.symm
    exact_mod_cast e
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

end Definitions

attribute [local instance] Ideal.Quotient.field

private theorem stabilizer_pair : ∀ (i : Fin 3) (s : S), s ≠ 1 → s i = i →
    ∀ u : S, u i = i → u = 1 ∨ u = s := by decide +kernel

/-- Inertia at the discriminant prime consists of the identity and one
transposition, determined by the simple root modulo 23. -/
theorem inertia_card_23 (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(23 : ℤ)})] : Nat.card (Q.inertia G) = 2 := by
  let := char_residue 23 Q
  obtain ⟨i, hi⟩ := common_fixed_point (reduced Q) (reduced_eq Q)
    (by simpa [reduced] using congrArg (Ideal.Quotient.mk Q) sum_roots)
  obtain ⟨t, ht, ht1⟩ := inertia23 Q delta disc
  have hn : perm t ≠ 1 := fun h ↦ ht1 (perm_bij.1 (h.trans (map_one perm).symm))
  refine (Nat.card_eq_two_iff' (1 : Q.inertia G)).mpr ⟨⟨t,ht⟩, ?_, ?_⟩
  · exact fun he ↦ ht1 (congrArg Subtype.val he)
  · rintro ⟨g,hg⟩ hne
    rcases stabilizer_pair i (perm t) hn (hi _ (.inr (inertia_action Q ht))) (perm g)
        (hi _ (.inr (inertia_action Q hg))) with h|h
    · exact (hne (Subtype.ext (perm_bij.1 (h.trans (map_one perm).symm)))).elim
    · exact Subtype.ext (perm_bij.1 h)

/-- The ramification index at every prime above 23 is exactly two. -/
theorem ramification_index_23 (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(23 : ℤ)})] :
    Ideal.ramificationIdx' (Ideal.span {(23 : ℤ)}) Q = 2 := by
  let P := Ideal.span {(23 : ℤ)}
  have : P.IsPrime := Ideal.isPrime_span_singleton_of_prime
    (Int.prime_iff_natAbs_prime.mpr (by decide : (23 : ℤ).natAbs.Prime))
  have h := inertia_card_23 Q
  rw [Ideal.card_inertia_eq_ramificationIdxIn P,
    Ideal.ramificationIdxIn_eq_ramificationIdx P Q G,
    ← Ideal.ramificationIdx'_eq_ramificationIdx P Q (by simp [P])] at h
  exact h

private theorem delta_notMem_sq (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(23 : ℤ)})] : delta ∉ Q ^ 2 := by
  intro h
  let P := Ideal.span {(23 : ℤ)}
  have h4 : P.map (algebraMap ℤ (𝓞 K)) ≤ Q ^ 4 := by
    rw [show P.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(23 : 𝓞 K)} by
      simp [P, Ideal.map_span], Ideal.span_singleton_le_iff_mem]
    have hh := Ideal.pow_mem_pow h 2
    rw [disc, ← pow_mul] at hh
    exact (Q ^ 4).neg_mem_iff.mp hh
  have e : Ideal.ramificationIdx' P Q = 2 := ramification_index_23 Q
  by_cases hx : ∃ n : ℕ, ∀ k, P.map (algebraMap ℤ (𝓞 K)) ≤ Q ^ k → k ≤ n
  · rw [Ideal.ramificationIdx'_eq_find hx] at e
    have := Nat.find_spec hx 4 h4
    omega
  · push Not at hx
    rw [Ideal.ramificationIdx'_eq_zero hx] at e
    contradiction

private theorem delta_mem_of_collision (J : Ideal (𝓞 K)) (i j : Fin 3) (hne : i ≠ j)
    (h : root i - root j ∈ J) : delta ∈ J := by
  have eq : Ideal.Quotient.mk J (root i) = Ideal.Quotient.mk J (root j) :=
    Ideal.Quotient.eq.mpr h
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [delta, map_mul, map_sub]
  by_cases h01 : Ideal.Quotient.mk J (root 0) = Ideal.Quotient.mk J (root 1)
  · rw [h01, sub_self, zero_mul, zero_mul]
  by_cases h12 : Ideal.Quotient.mk J (root 1) = Ideal.Quotient.mk J (root 2)
  · rw [h12, sub_self, mul_zero, zero_mul]
  by_cases h20 : Ideal.Quotient.mk J (root 2) = Ideal.Quotient.mk J (root 0)
  · rw [h20, sub_self, mul_zero]
  exfalso
  fin_cases i <;> fin_cases j <;> first
    | exact hne rfl
    | exact h01 eq
    | exact h01 eq.symm
    | exact h12 eq
    | exact h12 eq.symm
    | exact h20 eq
    | exact h20 eq.symm

/-- Every higher ramification group at 23 is trivial. -/
theorem wild_inertia_23 (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(23 : ℤ)})] : lowerRamification Q 1 = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  apply perm_bij.1
  rw [map_one]
  apply Equiv.ext
  intro i
  change perm g i = i
  by_contra hn
  apply delta_notMem_sq Q
  apply delta_mem_of_collision _ _ _ hn
  rw [root_action]
  exact Ideal.mem_inertia.mp hg (root i)
/-- All positive lower ramification groups at every finite place vanish. -/
theorem higher_ramification_trivial (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 K))
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] (i : ℕ) (hi : 1 ≤ i) :
    lowerRamification Q i = ⊥ := by
  by_cases hn : p = 23
  · subst p
    exact bot_unique ((lowerRamification_antitone Q hi).trans (wild_inertia_23 Q).le)
  · rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    apply unramified hn Q
    rw [← lowerRamification_zero]
    exact lowerRamification_antitone Q (Nat.zero_le i) hg

/-- The Swan conductor vanishes at every rational prime. -/
theorem swan_eq_zero (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 K))
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] : swanExponent rho Q = 0 :=
  swanExponent_of_tame _ _ (higher_ramification_trivial p Q 1 le_rfl)

/-- The only dimension drop occurs at 23. -/
theorem inertia_fixed_rank (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 K))
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    finrank ℂ (Representation.invariants (rho.comp (Q.inertia G).subtype)) =
      if p = 23 then 1 else 2 := by
  have hP : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [hp.out.ne_zero]
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP Q
  have : Finite ((𝓞 K) ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ
  obtain ⟨g,hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ G Q
  obtain ⟨B,_,hi,hf,_⟩ := local_factor p Q hg
  have he : Representation.invariants (rho.comp (Q.inertia G).subtype) = LinearMap.range B := by
    ext x
    rw [LinearMap.mem_range, ← hf, Representation.mem_invariants]
    exact ⟨fun h t ht ↦ h ⟨t,ht⟩, fun h t ↦ h t.val t.property⟩
  rw [he, LinearMap.finrank_range_of_inj hi, finrank_pi, Fintype.card_fin]

/-- At every prime above `p`, the Artin exponent is one at 23 and zero elsewhere. -/
theorem artin_exponent (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 K))
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    artinExponent rho Q = if p = 23 then 1 else 0 := by
  rw [artinExponent, swan_eq_zero p Q, fixedDefect, inertia_fixed_rank p Q,
    finrank_pi, Fintype.card_fin]
  split <;> norm_num

/-- The finite Artin conductor of the cubic representation is exactly 23. -/
theorem conductor_23 : IsArtinConductor rho 23 := by
  refine ⟨by decide, ?_⟩
  intro p hp Q hQ hP
  refine ⟨⟨1, higher_ramification_trivial p Q⟩, ?_⟩
  rw [artin_exponent p Q, (by decide : Nat.Prime 23).factorization]
  by_cases h : p = 23
  · simp [h]
  · simp [h, Finsupp.single_eq_of_ne h]

theorem conductor_iff (N : ℕ) : IsArtinConductor rho N ↔ N = 23 :=
  ⟨fun h ↦ h.unique conductor_23, fun e ↦ e.symm ▸ conductor_23⟩

open Complex in
/-- The conductor computed from ramification supplies exactly the
arithmetic scale in the completed product of the cubic representation. -/
theorem completed_eq_product_of_conductor {N : ℕ} (hN : IsArtinConductor rho N)
    (D : ∀ p : Nat.Primes, LocalModel p) {s : ℂ} (hs : 1 < s.re) :
    completed s = (↑(Real.sqrt (N : ℝ)) : ℂ) ^ s * (Gammaℝ s * Gammaℝ (s + 1)) *
      ∏' p, ((D p).denominator s)⁻¹ := by
  rw [(conductor_iff N).mp hN]
  norm_num only [Nat.cast_ofNat]
  exact completed_eq_product D hs

end
end Level23.Artin
