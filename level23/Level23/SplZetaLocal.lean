module
public import Level23.SplZetaFrob

/-! All splitting types and local factors, including primes dividing
the index of the cubic polynomial order. -/
@[expose] public section
open NumberField Ideal Polynomial
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section

theorem order_fixed (s : S) :
    let a := (Finset.univ.filter (fun i => s i = i)).card
    (a = 0 ∧ orderOf s = 3) ∨ (a = 1 ∧ orderOf s = 2) ∨ (a = 3 ∧ orderOf s = 1) := by
  have hh : ∀ t : S, let a := (Finset.univ.filter (fun i => t i = i)).card
      (a = 0 ∧ t^3 = 1 ∧ t ≠ 1 ∧ t^2 ≠ 1) ∨
      (a = 1 ∧ t^2 = 1 ∧ t ≠ 1) ∨ (a = 3 ∧ t = 1) := by decide +kernel
  rcases hh s with ⟨ha,h₃,h₁,h₂⟩|⟨ha,h₂,h₁⟩|⟨ha,h₁⟩
  · refine .inl ⟨ha,(orderOf_eq_iff (by decide : 0 < 3)).mpr ⟨h₃,?_⟩⟩
    intro n hn hpos
    rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
    · simpa only [pow_one] using h₁
    · exact h₂
  · refine .inr (.inl ⟨ha,(orderOf_eq_iff (by decide : 0 < 2)).mpr ⟨h₂,?_⟩⟩)
    intro n hn hpos
    rwa [show n = 1 by omega, pow_one]
  · exact .inr (.inr ⟨ha,by rw [h₁,orderOf_one]⟩)

variable (m : Parameter) (p : ℕ) [hp : Fact p.Prime]

def TypeData (Q : Ideal (𝓞 (L m))) (c e f k : ℕ) : Prop :=
  code m (disc m) p = c ∧ Q.ramificationIdx ℤ = e ∧ Q.inertiaDeg ℤ = f ∧
    (IdealSieve.above (L m) p).card = k

theorem splitting_type (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    TypeData m p Q 0 1 3 2 ∨ TypeData m p Q 1 1 2 3 ∨
      TypeData m p Q 2 2 1 3 ∨ TypeData m p Q 3 1 1 6 := by
  obtain ⟨a,he,hs⟩ := normalized_discr m
  have hc := prime_count m p Q
  have hr : Nat.card (Q.inertia Gal(L m/ℚ)) = Q.ramificationIdx ℤ := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (Q.under ℤ),
      Ideal.ramificationIdxIn_eq_ramificationIdx _ Q Gal(L m/ℚ)]
  by_cases hd : p ∣ (disc m).natAbs
  · have hn := (ramified_iff_factor m he hs p Q).mpr hd
    have hc₂ := ((datum m).reflection _ (inertia_common_label m Q) hn).1
    have ht := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(L m/ℚ)) (Q.under ℤ) Q
    rw [ramified_stabilizer m Q hn,hc₂] at ht
    have hf : Q.inertiaDeg ℤ = 1 := by omega
    rw [hc₂,hf] at hc
    exact .inr (.inr (.inl ⟨by rw [code,dite_eq_left hp.out,ite_eq_left hd],
      hr.symm.trans hc₂,hf,by omega⟩))
  have hu := not_ne_iff.mp (mt (ramified_iff_factor m he hs p Q).mp hd)
  have he₁ : Nat.card (Q.inertia Gal(L m/ℚ)) = 1 := by rw [hu,Subgroup.card_bot]
  have hr₁ := hr.symm.trans he₁
  rw [he₁] at hc
  have : Finite ((𝓞 (L m)) ⧸ Q) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.IsMaximal.ne_bot_of_isIntegral_int Q)
  obtain ⟨g,hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L m/ℚ) Q
  have hof := order_fixed (action m g)
  dsimp only at hof
  rw [← Prime.code_fixed m p hd Q hg, orderOf_injective _ (action_injective m),
    frob_order p Q hg hu] at hof
  rcases hof with ⟨h,hf⟩ | ⟨h,hf⟩ | ⟨h,hf⟩
  · rw [hf] at hc
    exact .inl ⟨h,hr₁,hf,by omega⟩
  · rw [hf] at hc
    exact .inr (.inl ⟨h,hr₁,hf,by omega⟩)
  · rw [hf] at hc
    exact .inr (.inr (.inr ⟨h,hr₁,hf,by omega⟩))

theorem splitting_ideal_factor :
    (∏ I ∈ IdealSieve.above (L m) p, (1 - X ^ I.inertiaDeg ℤ : ℤ[X])) =
      (1-X)*(1-C (detTerm m (disc m) p)*X)*explicitEuler m (disc m) p ^ 2 := by
  obtain ⟨Q,hQ,hp',_⟩ := exists_prime_frob (K := L m) p
  rw [prime_product m p Q,euler_formula,fourier_prime _ _ hp.out,detTerm]
  rcases splitting_type m p Q with ⟨h,_,hf,hc⟩ | ⟨h,_,hf,hc⟩ | ⟨h,_,hf,hc⟩ | ⟨h,_,hf,hc⟩ <;>
    rw [h,hf,hc] <;> norm_num <;> ring

theorem splitting_complex_factor :
    (∏ I ∈ IdealSieve.above (L m) p, (1 - X ^ I.inertiaDeg ℤ : ℤ[X])).map
      (Int.castRingHom ℂ) = (1-X)*(1-C (nebentypus (disc m) p)*X)*
        ((explicitEuler m (disc m) p).map (Int.castRingHom ℂ)) ^ 2 := by
  obtain ⟨a,he,_⟩ := normalized_discr m
  rw [splitting_ideal_factor,nebentypus_prime m he p]
  simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_C,
    Polynomial.map_X,Polynomial.map_pow,Int.coe_castRingHom]

end
end Level23.Artin.CubicFamily.Split
