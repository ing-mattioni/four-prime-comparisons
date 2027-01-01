module
public import Level23.ConductorMatrix

/-!
# Squarefree discriminants and the Artin conductor of a cubic action

Consider a monic integral cubic with a faithful permutation action on its
three roots in a Galois number field. The discriminant is the usual
`Cubic.discr` of Mathlib. We show that when it is squarefree every
ramified inertia group has order two, the positive ramification groups
vanish, and the conductor of the standard representation is the absolute
discriminant. No assumption on which primes ramify is made.
-/

@[expose] public section

open NumberField Module
open scoped Classical
namespace Level23.Artin
noncomputable section

/-- An integral factorization of a monic cubic and the faithful Galois
action on its three roots. Faithfulness allows arbitrary subgroups of S₃. -/
structure CubicDatum (L : Type*) [Field L] [NumberField L] where
  F : Cubic ℤ
  monic : F.a = 1
  x : Fin 3 → 𝓞 L
  coeff₂ : (F.b : 𝓞 L) = -(x 0 + x 1 + x 2)
  coeff₁ : (F.c : 𝓞 L) = x 0 * x 1 + x 0 * x 2 + x 1 * x 2
  coeff₀ : (F.d : 𝓞 L) = -(x 0 * x 1 * x 2)
  σ : Gal(L/ℚ) →* S
  faithful : Function.Injective σ
  action : ∀ g i, x (σ g i) = g • x i

variable {L : Type*} [Field L] [NumberField L]

/-- The three factors of the square root of the discriminant. -/
def CubicDatum.vandermonde (T : CubicDatum L) : 𝓞 L :=
  (T.x 0 - T.x 1) * (T.x 1 - T.x 2) * (T.x 2 - T.x 0)

theorem CubicDatum.discr_eq (T : CubicDatum L) :
    (T.F.discr : 𝓞 L) = T.vandermonde ^ 2 := by
  rw [Cubic.discr, T.monic]
  push_cast
  rw [T.coeff₂, T.coeff₁, T.coeff₀, CubicDatum.vandermonde]
  ring

omit [NumberField L] in
private theorem int_mem_iff {p : ℕ} (Q : Ideal (𝓞 L))
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (n : ℤ) :
    (n : 𝓞 L) ∈ Q ↔ (p : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton]
  simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) n).symm

/-- A triple root in characteristic p forces p² to divide the discriminant.
For p ≠ 3 we use the three quadratic expressions in the coefficients.
In characteristic 3 the two middle coefficients both vanish. -/
private theorem square_dvd_of_triple {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (φ : ℤ →+* R) (hφ : ∀ n : ℤ, φ n = 0 ↔ (p : ℤ) ∣ n)
    (F : Cubic ℤ) (ha : F.a = 1) (t : R)
    (hb : φ F.b = -(t + t + t)) (hc : φ F.c = t * t + t * t + t * t)
    (hd : φ F.d = -(t * t * t)) : (p : ℤ) * p ∣ F.discr := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases h3 : p = 3
  · subst p
    have hz : (3 : R) = 0 := by
      simpa using (hφ 3).mpr (by norm_num)
    have h₁ : (3 : ℤ) ∣ F.b := by
      apply (hφ _).mp
      rw [hb]
      linear_combination -t * hz
    have h₂ : (3 : ℤ) ∣ F.c := by
      apply (hφ _).mp
      rw [hc]
      linear_combination t ^ 2 * hz
    obtain ⟨b, hb'⟩ := h₁
    obtain ⟨c, hc'⟩ := h₂
    rw [Cubic.discr, ha, hb', hc']
    refine ⟨9 * b ^ 2 * c ^ 2 - 12 * c ^ 3 - 12 * b ^ 3 * F.d - 3 * F.d ^ 2 +
      18 * b * c * F.d, ?_⟩
    push_cast
    ring
  have hco : IsCoprime (p : ℤ) 3 := hp'.coprime_iff_not_dvd.mpr fun h ↦
    h3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
      (Int.natCast_dvd_natCast.mp (by simpa using h)))
  have h₁ : (p : ℤ) ∣ F.b ^ 2 - 3 * F.c := by
    rw [← hφ, map_sub, map_pow, map_mul, map_ofNat, hb, hc]
    ring
  have h₂ : (p : ℤ) ∣ F.c ^ 2 - 3 * F.b * F.d := by
    rw [← hφ, map_sub, map_pow, map_mul, map_mul, map_ofNat, hb, hc, hd]
    ring
  have h₃ : (p : ℤ) ∣ F.b * F.c - 9 * F.d := by
    rw [← hφ, map_sub, map_mul, map_mul, map_ofNat, hb, hc, hd]
    ring
  rw [← sq]
  apply hco.pow_left.dvd_of_dvd_mul_left
  rw [show 3 * F.discr =
    4 * ((F.b ^ 2 - 3 * F.c) * (F.c ^ 2 - 3 * F.b * F.d)) -
      (F.b * F.c - 9 * F.d) ^ 2 by rw [Cubic.discr, ha]; ring]
  exact dvd_sub (dvd_mul_of_dvd_right (by rw [sq]; exact mul_dvd_mul h₁ h₂) _) (pow_dvd_pow_of_dvd h₃ 2)

/-- A multiple root cannot have multiplicity three at any prime. -/
theorem CubicDatum.no_triple_root (T : CubicDatum L) (hs : Squarefree T.F.discr)
    (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 L))
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    ¬ ∀ i, Ideal.Quotient.mk Q (T.x i) = Ideal.Quotient.mk Q (T.x 0) := by
  intro h
  let φ := (Ideal.Quotient.mk Q).comp (algebraMap ℤ (𝓞 L))
  have hφ (n : ℤ) : φ n = 0 ↔ (p : ℤ) ∣ n := by
    change Ideal.Quotient.mk Q (algebraMap ℤ (𝓞 L) n) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simpa using int_mem_iff (p := p) Q n
  apply (Nat.prime_iff_prime_int.mp hp.out).not_isUnit
  apply hs
  apply square_dvd_of_triple hp.out φ hφ T.F T.monic (Ideal.Quotient.mk Q (T.x 0))
  · simpa [φ, h 1, h 2] using congrArg (Ideal.Quotient.mk Q) T.coeff₂
  · simpa [φ, h 1, h 2] using congrArg (Ideal.Quotient.mk Q) T.coeff₁
  · simpa [φ, h 1, h 2] using congrArg (Ideal.Quotient.mk Q) T.coeff₀

private theorem singleton_label {R : Type*} (r : Fin 3 → R) (h : ¬ ∀ i, r i = r 0) :
    ∃ i, ∀ j, r j = r i → j = i := by
  by_cases h₁ : r 1 = r 0
  · have h₂ : r 2 ≠ r 0 := fun he ↦ h (by intro i; fin_cases i <;> simp [h₁, he])
    exact ⟨2, by intro j; fin_cases j <;> simp [h₁, h₂.symm]⟩
  by_cases h₂ : r 2 = r 0
  · exact ⟨1, by intro j; fin_cases j <;> simp [h₂, Ne.symm h₁]⟩
  exact ⟨0, by intro j; fin_cases j <;> simp [h₁, h₂]⟩

/-- Inertia fixes at least one of the three labels in every residue characteristic. -/
theorem CubicDatum.inertia_fixes_label (T : CubicDatum L) (hs : Squarefree T.F.discr)
    (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ i, ∀ g ∈ Q.inertia Gal(L/ℚ), T.σ g i = i := by
  obtain ⟨i, hi⟩ := singleton_label _ (T.no_triple_root hs p Q)
  refine ⟨i, fun g hg ↦ hi _ ?_⟩
  rw [T.action, Ideal.Quotient.eq]
  exact Ideal.mem_inertia.mp hg (T.x i)

private theorem cubic_stab :
    ∀ (i : Fin 3) (s : S), s ≠ 1 → s i = i →
      (Finset.univ.filter (fun j ↦ s j = j)).card = 1 ∧
        ∀ u : S, u i = i → u = 1 ∨ u = s := by decide +kernel

/-- The nontrivial subgroup of a point stabilizer acts as a reflection. -/
theorem CubicDatum.reflection (T : CubicDatum L) (H : Subgroup Gal(L/ℚ))
    (hf : ∃ i, ∀ g ∈ H, T.σ g i = i) (hn : H ≠ ⊥) :
    Nat.card H = 2 ∧ finrank ℂ (Representation.invariants ((complexStd T.σ).comp H.subtype)) = 1 := by
  obtain ⟨i, hi⟩ := hf
  rw [Ne, Subgroup.eq_bot_iff_forall] at hn
  push Not at hn
  obtain ⟨t, ht, ht1⟩ := hn
  have hn' : T.σ t ≠ 1 := fun h ↦ ht1 (T.faithful (h.trans (map_one T.σ).symm))
  obtain ⟨hc, hu⟩ := cubic_stab i (T.σ t) hn' (hi t ht)
  have he (g) (hg : g ∈ H) : g = 1 ∨ g = t := by
    rcases hu (T.σ g) (hi g hg) with h|h
    · exact .inl (T.faithful (h.trans (map_one T.σ).symm))
    · exact .inr (T.faithful h)
  constructor
  · refine (Nat.card_eq_two_iff' (1 : H)).mpr ⟨⟨t, ht⟩, ?_, ?_⟩
    · exact fun h ↦ ht1 (congrArg Subtype.val h)
    · rintro ⟨g, hg⟩ h
      exact Subtype.ext ((he g hg).resolve_left (fun e ↦ h (Subtype.ext e)))
  obtain ⟨w, hw, hw'⟩ := std_fixed_line (T.σ t) hc
  have hspan : Representation.invariants ((complexStd T.σ).comp H.subtype) =
      Submodule.span ℂ {w} := by
    ext x
    rw [Representation.mem_invariants, Submodule.mem_span_singleton]
    constructor
    · intro h
      obtain ⟨c, hc'⟩ := (hw' x).mp (h ⟨t, ht⟩)
      exact ⟨c, hc'.symm⟩
    · rintro ⟨c, hc'⟩ ⟨g, hg⟩
      change complexStd T.σ g x = x
      rcases he g hg with rfl|rfl
      · rw [map_one]; rfl
      · exact (hw' x).mpr ⟨c, hc'.symm⟩
  rw [hspan, finrank_span_singleton hw]

/-- Any nontrivial congruence action identifies two of the three roots. -/
private theorem cubic_collision (T : CubicDatum L) (J : Ideal (𝓞 L))
    (h : J.inertia Gal(L/ℚ) ≠ ⊥) : T.vandermonde ∈ J := by
  rw [Ne, Subgroup.eq_bot_iff_forall] at h
  push Not at h
  obtain ⟨g, hg, hg1⟩ := h
  have he : ¬ ∀ i, T.σ g i = i :=
    fun h ↦ hg1 (T.faithful ((show T.σ g = 1 from Equiv.ext h).trans (map_one T.σ).symm))
  push Not at he
  obtain ⟨i, hi⟩ := he
  have eq : Ideal.Quotient.mk J (T.x (T.σ g i)) = Ideal.Quotient.mk J (T.x i) := by
    rw [T.action, Ideal.Quotient.eq]
    exact Ideal.mem_inertia.mp hg (T.x i)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [CubicDatum.vandermonde, map_mul, map_sub]
  generalize T.σ g i = j at eq hi
  by_cases h₁ : Ideal.Quotient.mk J (T.x 0) = Ideal.Quotient.mk J (T.x 1)
  · rw [h₁, sub_self, zero_mul, zero_mul]
  by_cases h₂ : Ideal.Quotient.mk J (T.x 1) = Ideal.Quotient.mk J (T.x 2)
  · rw [h₂, sub_self, mul_zero, zero_mul]
  by_cases h₃ : Ideal.Quotient.mk J (T.x 2) = Ideal.Quotient.mk J (T.x 0)
  · rw [h₃, sub_self, mul_zero]
  exfalso
  fin_cases i <;> fin_cases j <;> first
    | exact hi rfl
    | exact h₁ eq
    | exact h₁ eq.symm
    | exact h₂ eq
    | exact h₂ eq.symm
    | exact h₃ eq
    | exact h₃ eq.symm

omit [NumberField L] in
/-- A squarefree integer in Q^k puts the whole extended ideal (p) in Q^k.
This is cancellation of a factor coprime to p inside a primary ideal. -/
theorem prime_le_of_squarefree {p : ℕ} [hp : Fact p.Prime] (Q : Ideal (𝓞 L))
    [hq : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] {D : ℤ}
    (hs : Squarefree D) {n : ℕ} (hn : n ≠ 0) (hd : (D : 𝓞 L) ∈ Q ^ n) :
    (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ Q ^ n := by
  have hr : (Q ^ n).radical = Q := (Q.radical_pow hn).trans hq.isPrime.radical
  have hpr : (Q ^ n).IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical (by rw [hr]; exact hq)
  have hD : (p : ℤ) ∣ D := (int_mem_iff (p := p) Q D).mp (Ideal.pow_le_self hn hd)
  obtain ⟨u, rfl⟩ := hD
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  rw [Int.cast_mul] at hd
  have h' := (Ideal.isPrimary_iff.mp hpr).2 hd
  rw [hr, int_mem_iff (p := p) Q] at h'
  have hu : ¬ (p : ℤ) ∣ u := fun h ↦
    (Nat.prime_iff_prime_int.mp hp.out).not_isUnit (hs _ (mul_dvd_mul_left _ h))
  simpa using h'.resolve_right hu

variable [IsGalois ℚ L]

/-- In a Galois number field inertia order is the ramification index. -/
theorem card_inertia_cubic (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 L))
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    Nat.card (Q.inertia Gal(L/ℚ)) = Ideal.ramificationIdx' (Ideal.span {(p : ℤ)}) Q := by
  let P := Ideal.span {(p : ℤ)}
  have : P.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp.out)
  rw [Ideal.card_inertia_eq_ramificationIdxIn P,
    Ideal.ramificationIdxIn_eq_ramificationIdx P Q Gal(L/ℚ),
    ← Ideal.ramificationIdx'_eq_ramificationIdx P Q (by simp [P, hp.out.ne_zero])]

/-- Exactly the prime divisors of the squarefree discriminant ramify. -/
theorem CubicDatum.ramified_iff (T : CubicDatum L) (hs : Squarefree T.F.discr)
    (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 L)) [hq : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    Q.inertia Gal(L/ℚ) ≠ ⊥ ↔ p ∣ T.F.discr.natAbs := by
  rw [← Int.natCast_dvd, ← int_mem_iff (p := p) Q, T.discr_eq]
  constructor
  · exact fun h ↦ Ideal.pow_mem_of_mem Q (cubic_collision T Q h) 2 (by decide)
  intro h htriv
  have hd : (T.F.discr : 𝓞 L) ∈ Q ^ 2 := by
    rw [T.discr_eq]
    exact Ideal.pow_mem_pow (hq.isPrime.mem_of_pow_mem 2 h) 2
  have hmap := prime_le_of_squarefree (p := p) Q hs (by decide) hd
  have hle : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ Q :=
    Ideal.map_le_of_le_comap (Q.over_def _).le
  apply (Ideal.ramificationIdx'_ne_one_iff hle).mpr hmap
  rw [← card_inertia_cubic p Q, htriv]
  simp

/-- At every ramified prime the inertia group has order two. -/
theorem CubicDatum.ramification_index (T : CubicDatum L) (hs : Squarefree T.F.discr)
    (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    Ideal.ramificationIdx' (Ideal.span {(p : ℤ)}) Q =
      if p ∣ T.F.discr.natAbs then 2 else 1 := by
  rw [← card_inertia_cubic p Q]
  split
  · rename_i h
    exact (T.reflection _ (T.inertia_fixes_label hs p Q) ((T.ramified_iff hs p Q).mpr h)).1
  · rename_i h
    have ht := not_ne_iff.mp (mt (T.ramified_iff hs p Q).mp h)
    rw [ht]
    simp

/-- Tameness follows from the same discriminant calculation. Nontrivial
action modulo Q² would force ramification index at least four. -/
theorem CubicDatum.tame (T : CubicDatum L) (hs : Squarefree T.F.discr)
    (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] : lowerRamification Q 1 = ⊥ := by
  by_contra hn
  have hv := cubic_collision T (Q ^ 2) hn
  have hd : (T.F.discr : 𝓞 L) ∈ Q ^ 4 := by
    rw [T.discr_eq]
    simpa only [← pow_mul] using Ideal.pow_mem_pow hv 2
  have h4 := prime_le_of_squarefree (p := p) Q hs (by decide) hd
  have e := T.ramification_index hs p Q
  let P := Ideal.span {(p : ℤ)}
  by_cases hx : ∃ n : ℕ, ∀ k, P.map (algebraMap ℤ (𝓞 L)) ≤ Q ^ k → k ≤ n
  · rw [Ideal.ramificationIdx'_eq_find hx] at e
    have := Nat.find_spec hx 4 h4
    split at e <;> omega
  · push Not at hx
    rw [Ideal.ramificationIdx'_eq_zero hx] at e
    split at e <;> contradiction

/-- Local conductor exponent at every prime, including the primes 2 and 3. -/
theorem CubicDatum.local_exponent (T : CubicDatum L) (hs : Squarefree T.F.discr)
    (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    artinExponent (complexStd T.σ) Q = if p ∣ T.F.discr.natAbs then 1 else 0 := by
  rw [artinExponent, swanExponent_of_tame _ _ (T.tame hs p Q), add_zero]
  split
  · rename_i h
    have hr := (T.reflection _ (T.inertia_fixes_label hs p Q) ((T.ramified_iff hs p Q).mpr h)).2
    rw [fixedDefect, hr, finrank_pi, Fintype.card_fin]
    norm_num
  · rename_i h
    rw [not_ne_iff.mp (mt (T.ramified_iff hs p Q).mp h), fixedDefect_bot, Nat.cast_zero]

/-- The arithmetic conductor is the absolute value of the cubic discriminant. -/
theorem CubicDatum.conductor (T : CubicDatum L) (hs : Squarefree T.F.discr) :
    IsArtinConductor (complexStd T.σ) T.F.discr.natAbs := by
  have hs' := Int.squarefree_natAbs.mpr hs
  refine ⟨hs'.ne_zero, ?_⟩
  intro p hp Q hq hQ
  refine ⟨⟨1, fun j hj ↦ bot_unique ((lowerRamification_antitone Q hj).trans
    (T.tame hs p Q).le)⟩, ?_⟩
  rw [T.local_exponent hs p Q]
  split
  · rename_i h
    rw [Nat.factorization_eq_one_of_squarefree hs' hp.out h, Nat.cast_one]
  · rename_i h
    rw [Nat.factorization_eq_zero_of_not_dvd h, Nat.cast_zero]

/-- The same calculation in the matrix convention with the single
lower-numbering sum. -/
theorem CubicDatum.matrix_exponent (T : CubicDatum L) (hs : Squarefree T.F.discr)
    (p : ℕ) (Q : Ideal (𝓞 L)) (hp : p.Prime) (hq : Q.IsPrime) (hm : (p : 𝓞 L) ∈ Q) :
    matrixExponent (asMatrix (complexStd T.σ)) Q = (T.F.discr.natAbs.factorization p : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hmax, hover⟩ := prime_over_of_mem p Q hp hq hm
  obtain ⟨h, e⟩ := (T.conductor hs).2 p Q
  exact (matrixExponent_eq _ Q h).trans e.symm

omit [IsGalois ℚ L] in
/-- Negative discriminant rules out a real embedding. Hence every complex
conjugation is a nonidentity involution and acts by a transposition. -/
theorem CubicDatum.odd (T : CubicDatum L) (hn : T.F.discr < 0)
    (τ : L →+* ℂ) (c : Gal(L/ℚ)) (hc : ∀ x, τ (c x) = starRingEnd ℂ (τ x)) :
    LinearMap.trace ℂ _ (complexStd T.σ c) = 0 ∧ LinearMap.det (complexStd T.σ c) = -1 := by
  have hc' : ComplexEmbedding.IsConj τ c := RingHom.ext fun x ↦ (hc x).symm
  have hne : c ≠ 1 := by
    apply (ComplexEmbedding.isConj_ne_one_iff hc').mpr
    intro hr
    have hd := congrArg (hr.embedding.comp (algebraMap (𝓞 L) L)) T.discr_eq
    rw [map_pow, map_intCast] at hd
    exact absurd hd (ne_of_lt (lt_of_lt_of_le (by exact_mod_cast hn) (sq_nonneg _)))
  have hs : c * c = 1 := AlgEquiv.ext (ComplexEmbedding.isConj_apply_apply hc')
  have inv : ∀ s : S, s ≠ 1 → s * s = 1 →
      (Finset.univ.filter (fun i ↦ s i = i)).card = 1 := by decide +kernel
  have hf := inv (T.σ c) (fun h ↦ hne (T.faithful (h.trans (map_one T.σ).symm)))
    (by rw [← map_mul, hs, map_one])
  let M := (Int.castRingHom ℂ).mapMatrix (std (T.σ c))
  change LinearMap.trace ℂ _ M.toLin' = 0 ∧ LinearMap.det M.toLin' = -1
  rw [Matrix.trace_toLin'_eq, LinearMap.det_toLin']
  constructor
  · change ((std (T.σ c)).map (Int.castRingHom ℂ)).trace = 0
    rw [← AddMonoidHom.map_trace, std_trace, hf]
    simp
  · unfold M
    rw [← RingHom.map_det, std_det, ite_eq_left hf]
    simp

end
end Level23.Artin
