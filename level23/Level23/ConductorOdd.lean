module
public import Level23.OddFamily

/-!
# Conductors throughout the odd-parameter family

Write 4 − 27m² = a²D with D squarefree. Both the original discriminant
and D are congruent to 1 modulo 4. In the splitting field put x = δ/a,
with δ the Vandermonde product. Then x² = D and (1 + x)/2 is integral.
A transposition moves this last integer by −x, detecting ramification
without dividing by 2 in a residue field. This gives conductor |D| even
when the original polynomial discriminant has repeated prime factors.
-/

@[expose] public section

open NumberField Polynomial
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section

variable (m : Parameter)

private theorem delta_mod_four : ∃ k : ℤ, Δ m = 1 + 4 * k := by
  obtain ⟨u, hu⟩ := m.property
  refine ⟨-6 - 27 * (u : ℤ) - 27 * (u : ℤ) ^ 2, ?_⟩
  rw [Δ, hu]
  push_cast
  ring

private theorem factor_mod_four {a D : ℤ} (he : a ^ 2 * D = Δ m) :
    ∃ k : ℤ, D = 1 + 4 * k := by
  obtain ⟨k, hk⟩ := delta_mod_four m
  rw [hk] at he
  rcases Int.even_or_odd a with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · have hb : 4 * (u ^ 2 * D - k) = 1 := by linear_combination he
    omega
  · refine ⟨k - (u ^ 2 + u) * D, ?_⟩
    linear_combination he

private theorem delta_negative : Δ m < 0 := by
  have hn := discriminant_neg m
  unfold discriminant at hn
  unfold Δ
  exact_mod_cast hn

/-- Each inertia element is trivial or a transposition. Two different
transpositions cannot occur, since their product has no fixed letter. -/
theorem inertia_common_label (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] :
    ∃ i, ∀ g ∈ Q.inertia Gal(L m/ℚ), action m g i = i := by
  by_cases ht : Q.inertia Gal(L m/ℚ) = ⊥
  · refine ⟨0, ?_⟩
    intro g hg
    rw [ht, Subgroup.mem_bot] at hg
    rw [hg, map_one]
    rfl
  rw [Subgroup.eq_bot_iff_forall] at ht
  push Not at ht
  obtain ⟨g, hg, hg1⟩ := ht
  have hne : action m g ≠ 1 :=
    fun h ↦ hg1 (action_injective m (h.trans (map_one _).symm))
  obtain ⟨i, hi⟩ := inertia_fixed m Q g hg
  refine ⟨i, ?_⟩
  intro t ht
  have haux : ∀ (s u : S) (j : Fin 3), s ≠ 1 → s j = j →
      (∃ k, u k = k) → (∃ k, (s * u) k = k) → u j = j := by decide +kernel
  apply haux (action m g) _ _ hne hi (inertia_fixed m Q t ht)
  rw [← map_mul]
  exact inertia_fixed m Q _ ((Q.inertia Gal(L m/ℚ)).mul_mem hg ht)

open CubicInduction in
private theorem delta_neg_of_inertia (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    {g : Gal(L m/ℚ)} (hg : g ∈ Q.inertia Gal(L m/ℚ)) (hne : g ≠ 1) :
    g (d m) = -d m := by
  have hsq : g (d m) ^ 2 = d m ^ 2 := by rw [← map_pow, d_sq, g.commutes]
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left
  intro hd
  have hfix : g ∈ (E m).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact IntermediateField.adjoin_induction (motive := fun z _ ↦ g z = z) ℚ
      (by simpa using hd) (fun u ↦ g.commutes u)
      (fun z w _ _ hz hw ↦ by rw [map_add, hz, hw])
      (fun z _ hz ↦ by rw [map_inv₀, hz])
      (fun z w _ _ hz hw ↦ by rw [map_mul, hz, hw]) hy
  have haux : ∀ s : S, (s = 1 ∨ s = rot ∨ s = rot * rot) → (∃ i, s i = i) → s = 1 :=
    by decide +kernel
  apply hne
  apply action_injective m
  rw [map_one]
  exact haux _ ((mem_E m g).mp hfix) (inertia_fixed m Q g hg)

/-- The normalized square root and its integral half-translate. -/
theorem normalized_generator {a D : ℤ} (he : a ^ 2 * D = Δ m) :
    ∃ x y : 𝓞 (L m), x ^ 2 = (D : 𝓞 (L m)) ∧ (a : L m) * x = d m ∧
      2 * y = 1 + x := by
  have ha : a ≠ 0 := by
    intro h
    apply (delta_negative m).ne
    rw [← he, h]
    norm_num
  have ha' : (a : L m) ≠ 0 := by exact_mod_cast ha
  let z : L m := d m / a
  have hδ : d m ^ 2 = (Δ m : L m) := by
    rw [d_sq]
    simp [discriminant, Δ]
  have hz : z ^ 2 = (D : L m) := by
    rw [show z = d m / a from rfl, div_pow, hδ, ← he]
    push_cast
    field_simp
  have hi : IsIntegral ℤ z := by
    refine ⟨X ^ 2 - C D, monic_X_pow_sub_C _ (by decide), ?_⟩
    rw [← aeval_def, map_sub, map_pow, aeval_X, aeval_C]
    simpa using sub_eq_zero.mpr hz
  obtain ⟨k, hk⟩ := factor_mod_four m he
  have hD : (D : L m) = 1 + 4 * (k : L m) := by exact_mod_cast hk
  let w := (1 + z) / 2
  have hw : w ^ 2 - (w + (k : L m)) = 0 := by
    unfold w
    linear_combination (hz + hD) / 4
  have hj : IsIntegral ℤ w := by
    refine ⟨X ^ 2 - (X + C k), ?_, ?_⟩
    · apply monic_X_pow_sub
      compute_degree!
    · rw [← aeval_def, map_sub, map_pow, map_add, aeval_X, aeval_C]
      simpa using hw
  let x : 𝓞 (L m) := ⟨z, hi⟩
  let y : 𝓞 (L m) := ⟨w, hj⟩
  refine ⟨x, y, ?_, ?_, ?_⟩
  · apply IsFractionRing.injective (𝓞 (L m)) (L m)
    rw [map_pow, map_intCast]
    exact hz
  · change (a : L m) * (d m / a) = d m
    field_simp
  · apply IsFractionRing.injective (𝓞 (L m)) (L m)
    rw [map_mul, map_ofNat, map_add, map_one]
    exact mul_div_cancel₀ _ (by norm_num : (2 : L m) ≠ 0)

/-- Any nontrivial automorphism congruent to the identity modulo Q^n
forces the normalized discriminant into Q^(2n). -/
private theorem discr_mem_pow {a D : ℤ} (he : a ^ 2 * D = Δ m)
    (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] (n : ℕ) (hn : n ≠ 0)
    (h : (Q ^ n).inertia Gal(L m/ℚ) ≠ ⊥) : (D : 𝓞 (L m)) ∈ Q ^ (n * 2) := by
  rw [Ne, Subgroup.eq_bot_iff_forall] at h
  push Not at h
  obtain ⟨g, hg, hg1⟩ := h
  have hg' : g ∈ Q.inertia Gal(L m/ℚ) :=
    Ideal.mem_inertia.mpr fun x ↦ Ideal.pow_le_self hn (Ideal.mem_inertia.mp hg x)
  obtain ⟨x, y, hx, ha, hy⟩ := normalized_generator m he
  have ha0 : (a : L m) ≠ 0 := by
    have hne : a ≠ 0 := by
      intro h
      apply (delta_negative m).ne
      rw [← he, h]
      norm_num
    exact_mod_cast hne
  have hgx : g (x : L m) = -(x : L m) := by
    apply mul_left_cancel₀ ha0
    rw [mul_neg, ha, ← delta_neg_of_inertia m Q hg' hg1, ← ha, map_mul, map_intCast]
  have hy' := congrArg (algebraMap (𝓞 (L m)) (L m)) hy
  rw [map_mul, map_ofNat, map_add, map_one] at hy'
  change 2 * (y : L m) = 1 + (x : L m) at hy'
  have hg' := congrArg g hy'
  rw [map_mul, map_ofNat, map_add, map_one, hgx] at hg'
  have hs : g • y - y = -x := by
    apply IsFractionRing.injective (𝓞 (L m)) (L m)
    rw [map_sub, map_neg]
    change g (y : L m) - (y : L m) = -(x : L m)
    linear_combination (hg' - hy') / 2
  have hm := Ideal.mem_inertia.mp hg y
  rw [hs, Ideal.neg_mem_iff] at hm
  rw [← hx, pow_mul]
  exact Ideal.pow_mem_pow hm 2

private theorem factor_in_Q {p : ℕ} (Q : Ideal (𝓞 (L m)))
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (D : ℤ) :
    (D : 𝓞 (L m)) ∈ Q ↔ p ∣ D.natAbs := by
  rw [← Int.natCast_dvd, ← Ideal.mem_span_singleton]
  simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) D).symm

/-- The finite primes that ramify are exactly those with odd multiplicity
in the polynomial discriminant. -/
theorem ramified_iff_factor {a D : ℤ} (he : a ^ 2 * D = Δ m) (hs : Squarefree D)
    (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 (L m))) [hq : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    Q.inertia Gal(L m/ℚ) ≠ ⊥ ↔ p ∣ D.natAbs := by
  rw [← factor_in_Q m (p := p) Q]
  constructor
  · intro hn
    have hh := discr_mem_pow m he Q 1 (by decide) (by rwa [pow_one])
    exact Ideal.pow_le_self (by decide : 1 * 2 ≠ (0 : ℕ)) hh
  intro hd htriv
  obtain ⟨x, _, hx, _⟩ := normalized_generator m he
  have hd₂ : (D : 𝓞 (L m)) ∈ Q ^ 2 := by
    rw [← hx] at hd ⊢
    exact Ideal.pow_mem_pow (hq.isPrime.mem_of_pow_mem 2 hd) 2
  have hm := prime_le_of_squarefree (p := p) Q hs (by decide) hd₂
  have hle : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 (L m))) ≤ Q :=
    Ideal.map_le_of_le_comap (Q.over_def _).le
  apply (Ideal.ramificationIdx'_ne_one_iff hle).mpr hm
  rw [← card_inertia_cubic p Q, htriv]
  simp

/-- Tameness throughout the odd-parameter family, including at 2. -/
theorem tame_all (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] : lowerRamification Q 1 = ⊥ := by
  obtain ⟨a, D, he, hs⟩ := exists_sq_mul_squarefree (Δ m)
  by_contra hn
  have hh := discr_mem_pow m he Q 2 (by decide) hn
  have h4 := prime_le_of_squarefree (p := p) Q hs (by decide) hh
  have hne : Q.inertia Gal(L m/ℚ) ≠ ⊥ := by
    intro ht
    apply hn
    apply bot_unique
    exact (lowerRamification_antitone Q (Nat.zero_le 1)).trans
      ((lowerRamification_zero Q).le.trans ht.le)
  have e := ((datum m).reflection _ (inertia_common_label m Q) hne).1
  rw [card_inertia_cubic p Q] at e
  let P := Ideal.span {(p : ℤ)}
  by_cases hx : ∃ n : ℕ, ∀ k, P.map (algebraMap ℤ (𝓞 (L m))) ≤ Q ^ k → k ≤ n
  · rw [Ideal.ramificationIdx'_eq_find hx] at e
    have := Nat.find_spec hx 4 h4
    omega
  · push Not at hx
    rw [Ideal.ramificationIdx'_eq_zero hx] at e
    contradiction

/-- The conductor is the absolute value of the squarefree factor.
There is no squarefreeness condition on Δ itself. -/
theorem conductor_factor {a D : ℤ} (he : a ^ 2 * D = Δ m) (hs : Squarefree D) :
    IsArtinConductor (rep m) D.natAbs := by
  have hs' := Int.squarefree_natAbs.mpr hs
  refine ⟨hs'.ne_zero, ?_⟩
  intro p hp Q hq hQ
  refine ⟨⟨1, fun j hj ↦ bot_unique ((lowerRamification_antitone Q hj).trans
    (tame_all m p Q).le)⟩, ?_⟩
  rw [artinExponent, swanExponent_of_tame _ _ (tame_all m p Q), add_zero]
  by_cases h : p ∣ D.natAbs
  · have hr := ((datum m).reflection _ (inertia_common_label m Q)
      ((ramified_iff_factor m he hs p Q).mpr h)).2
    rw [Nat.factorization_eq_one_of_squarefree hs' hp.out h, Nat.cast_one, fixedDefect]
    change 1 = ((Module.finrank ℂ V -
      Module.finrank ℂ (Representation.invariants
        ((complexStd (datum m).σ).comp (Q.inertia Gal(L m/ℚ)).subtype)) : ℕ) : ℚ)
    rw [hr, Module.finrank_pi, Fintype.card_fin]
    norm_num
  · rw [Nat.factorization_eq_zero_of_not_dvd h,
      not_ne_iff.mp (mt (ramified_iff_factor m he hs p Q).mp h), fixedDefect_bot]

/-- Every odd parameter admits the conductor formula, unconditionally. -/
theorem conductor_all :
    ∃ a D : ℤ, a ^ 2 * D = Δ m ∧ Squarefree D ∧ IsArtinConductor (rep m) D.natAbs := by
  obtain ⟨a, D, he, hs⟩ := exists_sq_mul_squarefree (Δ m)
  exact ⟨a, D, he, hs, conductor_factor m he hs⟩

/-- The arithmetic conductors of the odd induced representations are
unbounded. Distinct discriminant squareclasses suffice, even when none
of the polynomial discriminants under consideration is squarefree. -/
theorem unbounded_conductors (B : ℕ) :
    ∃ (m : Parameter) (N : ℕ), OddInduced m ∧ IsArtinConductor (rep m) N ∧ B < N := by
  obtain ⟨f, ho, hd⟩ := Level23.CubicSquareclasses.family (B + 2)
  let t (i : Fin (B + 2)) : Parameter := ⟨f i, ho i⟩
  choose a D he hs hc using (fun i ↦ conductor_all (t i))
  have hneg (i) : D i < 0 := by
    by_contra! h
    have hu := mul_nonneg (sq_nonneg (a i)) h
    rw [he i] at hu
    exact (delta_negative _).not_ge hu
  by_contra! h
  let N (i) : Fin (B + 1) :=
    ⟨(D i).natAbs, Nat.lt_succ_of_le (h (t i) _ (oddInduced _) (hc i))⟩
  have hinj : Function.Injective N := by
    intro i j hij
    by_contra hn
    have h₀ : (D i).natAbs = (D j).natAbs := congrArg Fin.val hij
    have h₁ := hneg i
    have h₂ := hneg j
    have heq : D i = D j := by omega
    apply hd i j hn
    have hsq : IsSquare (Δ (t i) * Δ (t j)) := by
      refine ⟨a i * a j * D i, ?_⟩
      rw [← he i, ← he j, heq]
      ring
    rw [← Rat.isSquare_intCast_iff] at hsq
    simpa [Δ, t] using hsq
  have hcard := Fintype.card_le_of_injective N hinj
  simp only [Fintype.card_fin] at hcard
  omega

end
end Level23.Artin.CubicFamily
