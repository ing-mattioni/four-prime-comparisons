module
public import Level23.GeoPrimeLetter
public import Level23.GeoPrimeSum
public import Level23.FamSystem

/-! The local ideal factor for the full cubic field is the product of
the trivial factor and the corrected degree-two Artin factor. This is
valid for every prime, including primes dividing the index of the
power order. -/
@[expose] public section
open NumberField Ideal Polynomial
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section

variable (m : Parameter) (p : ℕ) [hp : Fact p.Prime]

namespace Prime

theorem code_fixed (hd : ¬ p ∣ (disc m).natAbs)
    (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q) :
    code m (disc m) p = (Finset.univ.filter (fun i => action m g i = i)).card := by
  rw [code,dite_eq_left hp.out,ite_eq_right hd]
  by_cases ha : p ∣ (Δ m).natAbs
  · obtain ⟨a,he,_⟩ := normalized_discr m
    rw [ite_eq_left ha,index_frob_iff m he p ha hd Q hg]
    by_cases h : g = 1
    · rw [ite_eq_left h,h,map_one]
      decide
    rw [ite_eq_right h]
    have hn : action m g ≠ 1 :=
      fun h' => h (action_injective m (h'.trans (map_one _).symm))
    have aux : ∀ s : S, s ≠ 1 → (∃ i, s i = i) →
        1 = (Finset.univ.filter (fun i => s i = i)).card := by decide +kernel
    exact aux _ hn (repeated_fixed m p ha Q hg)
  rw [ite_eq_right ha,frob_root_count m p ha Q hg]

theorem unramified_product (hd : ¬ p ∣ (disc m).natAbs) :
    primeProduct m p = (1-X)*explicitEuler m (disc m) p := by
  obtain ⟨a,he,hs⟩ := normalized_discr m
  have hu (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] :
      Q.inertia Gal(L m/ℚ) = ⊥ :=
    not_ne_iff.mp (mt (ramified_iff_factor m he hs p Q).mp hd)
  obtain ⟨Q,hQ,hp',g,hg⟩ := exists_prime_frob (K := L m) p
  let c := code m (disc m) p
  have hc : c = 0 ∨ c = 1 ∨ c = 3 := by
    unfold c
    rw [code_fixed m p hd Q hg]
    have aux : ∀ s : S,
        let n := (Finset.univ.filter (fun i => s i = i)).card
        n = 0 ∨ n = 1 ∨ n = 3 := by decide +kernel
    exact aux _
  rw [euler_formula,fourier_prime _ _ hp.out,detTerm]
  rcases hc with h|h|h
  · have H (I) (hi : I ∈ IdealSieve.above (Geom.F m) p) :
        I.ramificationIdx ℤ = 1 ∧ I.inertiaDeg ℤ ≠ 1 := by
      obtain ⟨R,hR,hr,s,hs,hf⟩ := prime_letter m p hi
      obtain ⟨hi',he'⟩ := hf (hu R)
      refine ⟨hi',fun hi₁ => ?_⟩
      have hh := (code_fixed m p hd R hs).symm.trans h
      have hpos : 0 < (Finset.univ.filter (fun i => action m s i = i)).card :=
        Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'.mp hi₁⟩⟩
      exact hpos.ne' hh
    unfold c at h
    rw [inert_product m p H,h]
    norm_num
    ring
  · have hx := (code_fixed m p hd Q hg).symm.trans h
    have aux : ∀ s : S, (Finset.univ.filter (fun i => s i = i)).card = 1 →
        (∃ i, s i ≠ i) ∧ (∃ j, s j = j) := by decide +kernel
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := aux _ hx
    obtain ⟨I,hI,hI',hf⟩ := letter_prime m p Q (hu Q) hg i
    obtain ⟨J,hJ,_,hf'⟩ := letter_prime m p Q (hu Q) hg j
    unfold c at h
    rw [mixed_product m p hI hI' (mt hf.mp hi) hJ (hf'.mpr hj),h]
    norm_num
    exact Or.inl (sub_eq_add_neg _ _)
  · have H (I) (hi : I ∈ IdealSieve.above (Geom.F m) p) :
        I.ramificationIdx ℤ = 1 ∧ I.inertiaDeg ℤ = 1 := by
      obtain ⟨R,hR,hr,s,hs,hf⟩ := prime_letter m p hi
      obtain ⟨hi',he'⟩ := hf (hu R)
      have aux : ∀ t : S, (Finset.univ.filter (fun i => t i = i)).card = 3 →
          t 0 = 0 := by decide +kernel
      exact ⟨hi',he'.mpr (aux _ ((code_fixed m p hd R hs).symm.trans h))⟩
    unfold c at h
    rw [split_product m p H,h]
    norm_num
    ring

end Prime

theorem cubic_ideal_factor :
    (∏ I ∈ IdealSieve.above (Geom.F m) p, (1 - X ^ I.inertiaDeg ℤ : ℤ[X])) =
      (1-X)*explicitEuler m (disc m) p := by
  by_cases hd : p ∣ (disc m).natAbs
  · obtain ⟨Q,hQ,hp',_,_⟩ := exists_prime_frob (K := L m) p
    obtain ⟨a,he,hs⟩ := normalized_discr m
    obtain ⟨I,hi,hr⟩ := Prime.ramified_prime m p Q
      ((ramified_iff_factor m he hs p Q).mpr hd)
    rw [explicitEuler,ite_eq_left hd]
    exact Prime.ramified_product m p hi hr
  exact Prime.unramified_product m p hd

end
end Level23.Artin.CubicFamily
