module
public import Level23.FamLocalBase

/-! Pass from relative to absolute Frobenius at degree-one primes.
At a degree-two prime above p, the p-th power map cannot fix the
residue field of the quadratic subfield. -/
@[expose] public section
open NumberField Ideal Polynomial
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section

variable (m : Parameter)

theorem local_card (I : Ideal (𝓞 (E m))) (Q : Ideal (𝓞 (L m)))
    [Q.IsMaximal] [Q.LiesOver I] :
    Nat.card (Q.inertia Gal(L m/ℚ)) = I.ramificationIdx ℤ := by
  have hr := ramificationIdx_eq_one_of_inertia_bot (E m) Q
    (inertia_bot_of_fixed_letter (E m) (cubic m) (action m) (action_injective m) Q
      (inertia_fixed m Q))
  rw [Ideal.card_inertia_eq_ramificationIdxIn (Q.under ℤ),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ Q Gal(L m/ℚ),
    Ideal.ramificationIdx_tower I Q, hr, mul_one]

theorem local_above (p : ℕ) [Fact p.Prime] {I : Ideal (𝓞 (E m))}
    (hi : I ∈ IdealSieve.above (E m) p) :
    ∃ Q : Ideal (𝓞 (L m)), Q.IsMaximal ∧ Q.LiesOver I ∧
      Q.LiesOver (Ideal.span {(p : ℤ)}) := by
  obtain ⟨hI,hP⟩ := IdealSieve.mem_above.mp hi
  obtain ⟨⟨Q,hQ,hq⟩⟩ := I.nonempty_primesOver (S := 𝓞 (L m))
  exact ⟨Q,hQ.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot
    (IdealSieve.data_of_mem hi).1.ne_zero Q),hq,Ideal.LiesOver.trans Q I _⟩

theorem frob_norm_prime (p : ℕ) [Fact p.Prime] {I : Ideal (𝓞 (E m))}
    (hi : I ∈ IdealSieve.above (E m) p) (hf : I.inertiaDeg ℤ = 1)
    {ψ : (E m).fixingSubgroup →* ℂ} {c : ClassGroup (𝓞 (E m)) →* ℂ}
    (hc : FrobValues m ψ c) :
    ∃ Q : Ideal (𝓞 (L m)), Q.IsMaximal ∧ Q.LiesOver I ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
      ∃ g : (E m).fixingSubgroup, IsArithFrobAt ℤ g.val Q ∧ classValue c I = ψ g := by
  obtain ⟨Q,hQ,hq,hP⟩ := local_above m p hi
  have : Finite ((𝓞 (L m)) ⧸ Q) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.IsMaximal.ne_bot_of_isIntegral_int Q)
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 (E m)) Gal(L m/E m) Q
  let U : Idelic.Place (E m) :=
    ⟨I,(IdealSieve.mem_above.mp hi).1,(IdealSieve.data_of_mem hi).1.ne_zero⟩
  let g := (E m).fixingSubgroupEquiv.symm σ
  refine ⟨Q,hQ,hq,hP,g,?_,hc U Q hQ hq σ hσ⟩
  have hn : Nat.card (𝓞 (E m) ⧸ Q.under (𝓞 (E m))) = p := by
    rw [← Q.over_def I]
    change I.absNorm = p
    rw [(IdealSieve.data_of_mem hi).2.2,hf,pow_one]
  intro x
  have hx := hσ x
  rw [hn] at hx
  rw [← Q.over_def (Ideal.span {(p : ℤ)}),Int.card_ideal_quot]
  exact hx

attribute [local instance] Ideal.Quotient.field

theorem frob_norm_square (p : ℕ) [hp : Fact p.Prime] {I : Ideal (𝓞 (E m))}
    (hi : I ∈ IdealSieve.above (E m) p) (hf : I.inertiaDeg ℤ = 2)
    (Q : Ideal (𝓞 (L m))) [Q.LiesOver I] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q) :
    g ∉ (E m).fixingSubgroup := by
  intro h
  have := Int.ideal_span_isMaximal_of_prime p
  have : I.IsMaximal := Ideal.primesOver.isMaximal ⟨I,IdealSieve.mem_above.mp hi⟩
  have : I.LiesOver (Ideal.span {(p : ℤ)}) := (IdealSieve.mem_above.mp hi).2
  let F := (𝓞 (E m)) ⧸ I
  let _ := char_residue p I
  let j : ZMod p →+* F := ZMod.castHom (m := p) dvd_rfl F
  have sur : Function.Surjective j := by
    intro x
    change x ∈ j.fieldRange
    rw [ZMod.fieldRange_castHom_eq_bot p, Subfield.mem_bot_iff_pow_eq_self F p]
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_of_liesOver Q I, map_sub, map_pow]
    let t := algebraMap (𝓞 (E m)) (𝓞 (L m)) u
    have ht : g • t = t := by
      apply Subtype.ext
      rw [IntermediateField.mem_fixingSubgroup_iff] at h
      exact h _ (u : E m).property
    have he := frob_reduction p Q hg t
    rw [ht, ← map_pow, eq_comm, Ideal.Quotient.eq] at he
    exact he
  have hle : I.absNorm ≤ p := by
    have he := Nat.card_le_card_of_surjective j sur
    have hz : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card,ZMod.card]
    rw [hz] at he
    exact he
  rw [(IdealSieve.data_of_mem hi).2.2,hf,sq] at hle
  exact (lt_of_lt_of_le (lt_mul_of_one_lt_right hp.out.pos hp.out.one_lt) hle).false

end
end Level23.Artin.CubicFamily
