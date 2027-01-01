module
public import Level23.FamLocalCharacters
public import Level23.FamLocalFrob
public import Level23.FamLocalSplit
public import Level23.FamAnalytic

/-!
Comparison in ℂ[X] of the local norm factors of an inducing ideal class
character, the actual Frobenius on inertia invariants, and a polynomial
computed over the prime field. All primes are included, even when p
divides the index of the cubic polynomial order.
-/
@[expose] public section
open NumberField Ideal Polynomial
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section
variable (m : Parameter) {a D : ℤ}

private theorem map_eq_of_euler (he : a ^ 2 * D = Δ m) (hs : Squarefree D)
    (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {g : Gal(L m/ℚ)}
    (hg : IsArithFrobAt ℤ g Q) {P : ℤ[X]} (hP : HasEuler m Q g P) :
    P.map (Int.castRingHom ℂ) = (explicitEuler m D p).map (Int.castRingHom ℂ) := by
  obtain ⟨_,h⟩ := hP
  obtain ⟨_,h'⟩ := all_factors_explicit m he hs p Q hg
  exact h.symm.trans h'

theorem ramified_class_trivial {ψ : (E m).fixingSubgroup →* ℂ}
    {c : ClassGroup (𝓞 (E m)) →* ℂ} (hc : FrobValues m ψ c)
    (p : ℕ) [Fact p.Prime] {I : Ideal (𝓞 (E m))} (hi : I ∈ IdealSieve.above (E m) p)
    (hr : I.ramificationIdx ℤ = 2) (hf : I.inertiaDeg ℤ = 1) :
    classValue c I = 1 ∧ ∃ Q : Ideal (𝓞 (L m)), Q.IsMaximal ∧
      Q.LiesOver (Ideal.span {(p : ℤ)}) ∧ Q.inertia Gal(L m/ℚ) ≠ ⊥ ∧
      ∃ g : Gal(L m/ℚ), IsArithFrobAt ℤ g Q := by
  obtain ⟨Q,hQ,hq,hP,g,hg,hI⟩ := frob_norm_prime m p hi hf hc
  have hn : Q.inertia Gal(L m/ℚ) ≠ ⊥ := by
    rw [Ne,← Subgroup.card_eq_one,local_card m I Q,hr]
    decide
  refine ⟨?_,Q,hQ,hP,hn,g.val,hg⟩
  have hg' := hg.mem_stabilizer
  rw [ramified_stabilizer m Q hn] at hg'
  have hg1 : g = 1 := Subtype.ext (eq_one_of_fixed_letter (action m) (action_injective m)
    (E m).fixingSubgroup ((IsGalois.card_fixingSubgroup_eq_finrank (E m)).trans (cubic m))
    g.property (inertia_fixed m Q _ hg'))
  rw [hI,hg1,map_one]

/-- Every prime ideal of the quadratic field over p occurs once, with its own
residue degree. The class character need not be faithful on the class group. -/
theorem class_euler_explicit (he : a ^ 2 * D = Δ m) (hs : Squarefree D)
    {ψ : (E m).fixingSubgroup →* ℂ} {c : ClassGroup (𝓞 (E m)) →* ℂ}
    (hψ : orderOf ψ = 3) (hc : FrobValues m ψ c) (p : ℕ) [hp : Fact p.Prime] :
    (∏ I ∈ IdealSieve.above (E m) p, (1 - C (classValue c I) * X ^ I.inertiaDeg ℤ)) =
      (explicitEuler m D p).map (Int.castRingHom ℂ) := by
  have hspan : classValue c (Ideal.span {(p : 𝓞 (E m))}) = 1 :=
    classValue_span c (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rcases quadratic_above (quadratic m) p with
    ⟨I,hset,hr,hf⟩|⟨I,hset,hr,hf,hsI⟩|⟨I,J,hset,hij,hr,hf,hf',hpair⟩
  · have hi : I ∈ IdealSieve.above (E m) p := by simp [hset]
    obtain ⟨hcI,Q,hQ,hP,hn,g,hg⟩ := ramified_class_trivial m hc p hi hr hf
    rw [hset,Finset.prod_singleton,hcI,hf,pow_one,map_one,one_mul]
    simpa using map_eq_of_euler m he hs p Q hg (ramified_factor m Q hn hg).2
  · have hi : I ∈ IdealSieve.above (E m) p := by simp [hset]
    obtain ⟨Q,hQ,hq,hP⟩ := local_above m p hi
    have : Finite ((𝓞 (L m)) ⧸ Q) :=
      Ring.HasFiniteQuotients.finiteQuotient (Ideal.IsMaximal.ne_bot_of_isIntegral_int Q)
    obtain ⟨g,hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L m/ℚ) Q
    have ht := Subgroup.card_eq_one.mp ((local_card m I Q).trans hr)
    rw [hset,Finset.prod_singleton,hf,hsI,hspan,map_one,one_mul]
    exact (inert_polynomial m (frob_norm_square m p hi hf Q hg)).trans
      (map_eq_of_euler m he hs p Q hg (full_factor m Q ht g))
  · have hi : I ∈ IdealSieve.above (E m) p := by simp [hset]
    obtain ⟨Q,hQ,hq,hP,g,hg,hI⟩ := frob_norm_prime m p hi hf hc
    have ht := Subgroup.card_eq_one.mp ((local_card m I Q).trans hr)
    have hv : ψ g * classValue c J = 1 := by rw [← hI,← classValue_mul,hpair,hspan]
    rw [hset,Finset.prod_pair hij,hf,hf',pow_one,hI]
    exact (split_polynomial m hψ g _ hv).trans
      (map_eq_of_euler m he hs p Q hg (full_factor m Q ht g.val))

theorem class_euler_artin (he : a ^ 2 * D = Δ m) (hs : Squarefree D)
    {ψ : (E m).fixingSubgroup →* ℂ} {c : ClassGroup (𝓞 (E m)) →* ℂ}
    (hψ : orderOf ψ = 3) (hc : FrobValues m ψ c) (p : ℕ) [Fact p.Prime]
    (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q) :
    ∃ h : ∀ v ∈ fixedSpace m Q, rep m g v ∈ fixedSpace m Q,
      ((rep m g).restrict h).charpoly.reverse =
        ∏ I ∈ IdealSieve.above (E m) p, (1 - C (classValue c I) * X ^ I.inertiaDeg ℤ) := by
  rw [class_euler_explicit m he hs hψ hc p]
  exact all_factors_explicit m he hs p Q hg

end
end Level23.Artin.CubicFamily
