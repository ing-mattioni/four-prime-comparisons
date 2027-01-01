module
public import Level23.ConductorOdd

/-!
# Frobenius and local Euler polynomials in the odd-parameter family

At primes away from the discriminant of X³ − X − m, reduction gives
three distinct geometric roots. Frobenius fixes precisely the labels
coming from roots in the prime field. At a ramified prime the correct
space is the inertia-invariant line. The ramified criterion uses the
squarefree factor, because a polynomial discriminant may have extra
square divisors.
-/

@[expose] public section

open NumberField Polynomial
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section

variable (m : Parameter)

/-- Number of distinct roots of the cubic in the prime field. -/
def rootsMod (p : ℕ) [Fact p.Prime] : ℕ :=
  (Finset.univ.filter fun x : ZMod p ↦ x^3 - x - m.val = 0).card

def residue (Q : Ideal (𝓞 (L m))) (i : Fin 3) : (𝓞 (L m)) ⧸ Q :=
  Ideal.Quotient.mk Q (r m i)

/-- The three labeled roots give the polynomial factorization in every
residue field, even when two of the labels coincide after reduction. -/
theorem reduced_factorization (Q : Ideal (𝓞 (L m))) (z : (𝓞 (L m)) ⧸ Q) :
    z^3 - z - m.val = (z - residue m Q 0) * (z - residue m Q 1) * (z - residue m Q 2) := by
  let R := Ideal.Quotient.mk Q
  have hb : residue m Q 0 + residue m Q 1 + residue m Q 2 = 0 := by
    simpa [R, residue] using congrArg R (sum m)
  have hc : residue m Q 0 * residue m Q 1 + residue m Q 0 * residue m Q 2 +
      residue m Q 1 * residue m Q 2 = -1 := by
    simpa [R, residue, datum] using (congrArg R (datum m).coeff₁).symm
  have hd : residue m Q 0 * residue m Q 1 * residue m Q 2 = m.val := by
    simpa [R, residue, datum] using (congrArg R (datum m).coeff₀).symm
  linear_combination z ^ 2 * hb - z * hc + hd

attribute [local instance] Ideal.Quotient.field

theorem reduced_roots (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] (z : (𝓞 (L m)) ⧸ Q) :
    z^3 - z - m.val = 0 ↔ ∃ i, residue m Q i = z := by
  rw [reduced_factorization]
  simp only [mul_eq_zero, sub_eq_zero, Fin.exists_fin_succ]
  simp [or_assoc, eq_comm]

theorem residue_injective (p : ℕ) (h : ¬ p ∣ (Δ m).natAbs)
    (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    Function.Injective (residue m Q) := by
  have hn : Ideal.Quotient.mk Q (datum m).vandermonde ≠ 0 := by
    intro he
    apply h
    rw [← Int.natCast_dvd, ← Ideal.mem_span_singleton,
      Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}), ← discr_datum,
      show algebraMap ℤ (𝓞 (L m)) (datum m).F.discr = ((datum m).F.discr : 𝓞 (L m)) by simp,
      (datum m).discr_eq, ← Ideal.Quotient.eq_zero_iff_mem, map_pow, he]
    norm_num
  change Ideal.Quotient.mk Q ((r m 0 - r m 1) * (r m 1 - r m 2) * (r m 2 - r m 0)) ≠ 0 at hn
  simp only [map_mul, map_sub, ne_eq, mul_eq_zero, sub_eq_zero, not_or] at hn
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hn
  intro i j hij
  unfold residue at hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (h₁ hij).elim
    | exact (h₁ hij.symm).elim
    | exact (h₂ hij).elim
    | exact (h₂ hij.symm).elim
    | exact (h₃ hij).elim
    | exact (h₃ hij.symm).elim

theorem residue_frob (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 (L m)))
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q)
    (i : Fin 3) : residue m Q (action m g i) = residue m Q i ^ p := by
  rw [residue, r_action, frob_reduction p Q hg]
  rfl

/-- Frobenius fixes the rational roots, including at the primes 2 and 3. -/
theorem frob_root_count (p : ℕ) [Fact p.Prime] (h : ¬ p ∣ (Δ m).natAbs)
    (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q) :
    (Finset.univ.filter (fun i ↦ action m g i = i)).card = rootsMod m p := by
  let F := (𝓞 (L m)) ⧸ Q
  let _ := char_residue p Q
  let j : ZMod p →+* F := ZMod.castHom (m := p) dvd_rfl F
  have fixed (x : F) : x ^ p = x ↔ ∃ y : ZMod p, j y = x := by
    rw [← Subfield.mem_bot_iff_pow_eq_self F p, ← ZMod.fieldRange_castHom_eq_bot p]
    exact RingHom.mem_fieldRange
  have ha := residue_injective m p h Q
  rw [rootsMod, ← Finset.card_image_of_injective _ ha,
    ← Finset.card_image_of_injective _ j.injective]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨y, hy⟩ := (fixed _).mp
      ((residue_frob m p Q hg i).symm.trans (congrArg (residue m Q) hi))
    refine ⟨y, j.injective ?_, hy⟩
    rw [map_sub, map_sub, map_pow, map_natCast, map_zero, hy]
    exact (reduced_roots m Q _).mpr ⟨i, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' : (j y)^3 - j y - m.val = 0 := by
      simpa only [map_sub, map_pow, map_natCast, map_zero] using congrArg j hy
    obtain ⟨i, hi⟩ := (reduced_roots m Q _).mp hy'
    refine ⟨i, ha ?_, hi⟩
    rw [residue_frob m p Q hg, hi]
    exact (fixed _).mpr ⟨y, rfl⟩

private theorem det_sign (s : S) : (std s).det = (Equiv.Perm.sign s : ℤˣ) := by
  revert s
  decide +kernel

/-- On the full two-dimensional space the determinant is the sign character. -/
theorem determinant_sign (g : Gal(L m/ℚ)) :
    LinearMap.det (rep m g) = (((Equiv.Perm.sign (action m g) : ℤˣ) : ℤ) : ℂ) := by
  change LinearMap.det ((Int.castRingHom ℂ).mapMatrix (std (action m g))).toLin' = _
  rw [LinearMap.det_toLin', ← RingHom.map_det, det_sign]
  rfl

/-- Frobenius trace and determinant computed from the prime-field root count. -/
theorem trace_det_roots (p : ℕ) [Fact p.Prime] (h : ¬ p ∣ (Δ m).natAbs)
    (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q) :
    LinearMap.trace ℂ V (rep m g) = (rootsMod m p : ℂ) - 1 ∧
      LinearMap.det (rep m g) = if rootsMod m p = 1 then -1 else 1 := by
  have hf := frob_root_count m p h Q hg
  let M := (Int.castRingHom ℂ).mapMatrix (std (action m g))
  change LinearMap.trace ℂ V M.toLin' = _ ∧ LinearMap.det M.toLin' = _
  rw [Matrix.trace_toLin'_eq, LinearMap.det_toLin']
  constructor
  · change ((std (action m g)).map (Int.castRingHom ℂ)).trace = _
    rw [← AddMonoidHom.map_trace, std_trace, hf]
    simp
  · unfold M
    rw [← RingHom.map_det, std_det, hf]
    split <;> simp

/-- Euler denominator computed only from the prime-field roots. -/
def rootEuler (p : ℕ) [Fact p.Prime] : ℤ[X] :=
  1 - C ((rootsMod m p : ℤ) - 1) * X + C (if rootsMod m p = 1 then (-1 : ℤ) else 1) * X^2

/-- The subspace on which the local Artin polynomial is computed. -/
abbrev fixedSpace (Q : Ideal (𝓞 (L m))) : Submodule ℂ V :=
  Representation.invariants ((rep m).comp (Q.inertia Gal(L m/ℚ)).subtype)

/-- A polynomial is the reversed characteristic polynomial on the actual
inertia invariants, with the Frobenius action restricted to that subspace. -/
def HasEuler (Q : Ideal (𝓞 (L m))) (g : Gal(L m/ℚ)) (P : ℤ[X]) : Prop :=
  ∃ h : ∀ v ∈ fixedSpace m Q, rep m g v ∈ fixedSpace m Q,
    ((rep m g).restrict h).charpoly.reverse = P.map (Int.castRingHom ℂ)

/-- In the absence of inertia one may use the full integral matrix. -/
theorem full_factor (Q : Ideal (𝓞 (L m))) (ht : Q.inertia Gal(L m/ℚ) = ⊥)
    (g : Gal(L m/ℚ)) :
    HasEuler m Q g (1 - C (std (action m g)).trace * X + C (std (action m g)).det * X^2) := by
  have hall (v : V) : v ∈ fixedSpace m Q := by
    rintro ⟨t, hh⟩
    change rep m t v = v
    rw [ht, Subgroup.mem_bot] at hh
    rw [hh, map_one]
    rfl
  have htop : fixedSpace m Q = ⊤ := top_unique fun v _ ↦ hall v
  let e := LinearEquiv.ofTop (fixedSpace m Q) htop
  let h : ∀ v ∈ fixedSpace m Q, rep m g v ∈ fixedSpace m Q := fun v _ ↦ hall _
  have he : e.conj ((rep m g).restrict h) = rep m g := by
    apply LinearMap.ext
    intro v
    rfl
  refine ⟨h, ?_⟩
  rw [← e.charpoly_conj, he, ← matrix_factor, ← Matrix.reverse_charpoly,
    ← Matrix.charpoly_toLin']
  rfl

/-- Unramified Euler polynomial at every prime of good polynomial reduction. -/
theorem good_factor (p : ℕ) [Fact p.Prime] (h : ¬ p ∣ (Δ m).natAbs)
    (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q) :
    HasEuler m Q g (rootEuler m p) := by
  have ht : Q.inertia Gal(L m/ℚ) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro t ht
    apply action_injective m
    rw [map_one]
    apply Equiv.ext
    intro i
    apply residue_injective m p h Q
    rw [residue, r_action, residue, Ideal.Quotient.eq]
    exact ht _
  have e := full_factor m Q ht g
  rw [std_trace, std_det, frob_root_count m p h Q hg] at e
  exact e

private theorem fixed_conjugate :
    ∀ (i : Fin 3) (s u : S), s ≠ 1 → s i = i → (u * s * u⁻¹) i = i →
      u = 1 ∨ u = s := by decide +kernel

open scoped Pointwise in
/-- At a ramified prime the decomposition group coincides with inertia.
Conjugation by a stabilizer element preserves the unique transposition. -/
theorem ramified_stabilizer (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    (hn : Q.inertia Gal(L m/ℚ) ≠ ⊥) :
    MulAction.stabilizer Gal(L m/ℚ) Q = Q.inertia Gal(L m/ℚ) := by
  apply le_antisymm _ Q.inertia_le_stabilizer
  intro g hg
  rw [Ne, Subgroup.eq_bot_iff_forall] at hn
  push Not at hn
  obtain ⟨t, ht, ht1⟩ := hn
  have ht' : action m t ≠ 1 := fun e ↦ ht1 (action_injective m (e.trans (map_one _).symm))
  have hconj : g * t * g⁻¹ ∈ Q.inertia Gal(L m/ℚ) := by
    have e := Ideal.inertia_smul g Q
    rw [MulAction.mem_stabilizer_iff.mp hg] at e
    rw [e]
    exact ⟨t, ht, rfl⟩
  obtain ⟨i, hi⟩ := inertia_common_label m Q
  have hi' := hi _ hconj
  rw [map_mul, map_mul, map_inv] at hi'
  rcases fixed_conjugate i (action m t) (action m g) ht' (hi _ ht) hi' with h|h
  · rw [action_injective m (h.trans (map_one _).symm)]
    exact Subgroup.one_mem _
  · rw [action_injective m h]
    exact ht

/-- At each ramified place the Frobenius action on inertia invariants
is the identity on a line. Its Euler denominator is exactly 1 − X. -/
theorem ramified_factor (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    (hn : Q.inertia Gal(L m/ℚ) ≠ ⊥) {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q) :
    Module.finrank ℂ (fixedSpace m Q) = 1 ∧ HasEuler m Q g (1 - X) := by
  have hg' := hg.mem_stabilizer
  rw [ramified_stabilizer m Q hn] at hg'
  have he (v : V) (hv : v ∈ fixedSpace m Q) : rep m g v = v := hv ⟨g, hg'⟩
  have h : ∀ v ∈ fixedSpace m Q, rep m g v ∈ fixedSpace m Q :=
    fun v hv ↦ (he v hv).symm ▸ hv
  have hh : (rep m g).restrict h = 1 := LinearMap.ext fun v ↦ Subtype.ext (he v.val v.property)
  have hr : Module.finrank ℂ (fixedSpace m Q) = 1 :=
    ((datum m).reflection _ (inertia_common_label m Q) hn).2
  refine ⟨hr, h, ?_⟩
  rw [hh, LinearMap.charpoly_one, hr, pow_one]
  simpa [Matrix.charpoly_one, Matrix.charpolyRev] using
    (Matrix.reverse_charpoly (1 : Matrix (Fin 1) (Fin 1) ℂ))

/-- All local factors, including primes dividing the index of the chosen
polynomial order. At such unramified primes we retain the Frobenius matrix. -/
theorem all_factors {a D : ℤ} (he : a ^ 2 * D = Δ m) (hs : Squarefree D)
    (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q) :
    HasEuler m Q g (if p ∣ D.natAbs then 1 - X else if p ∣ (Δ m).natAbs then
      1 - C (std (action m g)).trace * X + C (std (action m g)).det * X^2
      else rootEuler m p) := by
  split
  · rename_i h
    exact (ramified_factor m Q ((ramified_iff_factor m he hs p Q).mpr h) hg).2
  · rename_i h
    split
    · exact full_factor m Q (not_ne_iff.mp (mt (ramified_iff_factor m he hs p Q).mp h)) g
    · rename_i h'
      exact good_factor m p h' Q hg

private theorem two_residues (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    (hn : Q.inertia Gal(L m/ℚ) ≠ ⊥) :
    (Finset.univ.image (residue m Q)).card = 2 := by
  let R := Ideal.Quotient.mk Q
  have hdistinct : ¬ ∀ i, residue m Q i = residue m Q 0 := by
    intro hall
    have hs := congrArg R (sum m)
    have hp := congrArg R (pair m 0 1 (by decide))
    unfold residue at hall
    rw [map_add, map_add, map_zero, hall 1, hall 2] at hs
    rw [map_add, map_add, map_pow, map_pow, map_mul, map_one, hall 1] at hp
    apply one_ne_zero (α := (𝓞 (L m)) ⧸ Q)
    linear_combination R (r m 0) * hs - hp
  push Not at hdistinct
  obtain ⟨i, hi⟩ := hdistinct
  have hlow : 1 < (Finset.univ.image (residue m Q)).card :=
    Finset.one_lt_card.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), _,
      Finset.mem_image_of_mem _ (Finset.mem_univ 0), hi⟩
  have hup : (Finset.univ.image (residue m Q)).card < (Finset.univ : Finset (Fin 3)).card := by
    refine lt_of_le_of_ne Finset.card_image_le ?_
    intro h
    have hinj := Finset.card_image_iff.mp h
    apply hn
    rw [Subgroup.eq_bot_iff_forall]
    intro t ht
    apply action_injective m
    rw [map_one]
    apply Equiv.ext
    intro j
    apply hinj (Finset.mem_univ _) (Finset.mem_univ _)
    change residue m Q (action m t j) = residue m Q j
    rw [residue, r_action, residue, Ideal.Quotient.eq]
    exact ht _
  rw [Finset.card_univ, Fintype.card_fin] at hup
  omega

/-- At ramified primes there are two distinct prime-field roots. The trace
on inertia invariants is therefore again the root count minus one. -/
theorem ramified_roots (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (hn : Q.inertia Gal(L m/ℚ) ≠ ⊥)
    {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q) : rootsMod m p = 2 := by
  let F := (𝓞 (L m)) ⧸ Q
  let _ := char_residue p Q
  let j : ZMod p →+* F := ZMod.castHom (m := p) dvd_rfl F
  have hg' := hg.mem_stabilizer
  rw [ramified_stabilizer m Q hn] at hg'
  have fixed (i) : ∃ y : ZMod p, j y = residue m Q i := by
    rw [← RingHom.mem_fieldRange, ZMod.fieldRange_castHom_eq_bot p,
      Subfield.mem_bot_iff_pow_eq_self F p, ← residue_frob m p Q hg]
    rw [residue, r_action, residue, Ideal.Quotient.eq]
    exact hg' _
  rw [rootsMod, ← Finset.card_image_of_injective _ j.injective, ← two_residues m Q hn]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply (reduced_roots m Q _).mp
    simpa only [map_sub, map_pow, map_natCast, map_zero] using congrArg j hy
  · rintro ⟨i, rfl⟩
    obtain ⟨y, hy⟩ := fixed i
    refine ⟨y, j.injective ?_, hy⟩
    rw [map_sub, map_sub, map_pow, map_natCast, map_zero, hy]
    exact (reduced_roots m Q _).mpr ⟨i, rfl⟩

/-- The factor from the distinct-root count with the quadratic term
removed at ramified primes. -/
def rootsDenominator (p : ℕ) [Fact p.Prime] : ℤ[X] :=
  1 - C ((rootsMod m p : ℤ) - 1) * X +
    C (if p ∣ (Δ m).natAbs then 0 else if rootsMod m p = 1 then (-1 : ℤ) else 1) * X^2

/-- For squarefree discriminant the root-count formula holds at every prime. -/
theorem squarefree_all_factors (hs : Squarefree (Δ m)) (p : ℕ) [Fact p.Prime]
    (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q) : HasEuler m Q g (rootsDenominator m p) := by
  by_cases h : p ∣ (Δ m).natAbs
  · have hn := (ramified_iff_factor m (a := 1) (by simp) hs p Q).mpr h
    have hr := ramified_roots m p Q hn hg
    simpa [rootsDenominator, hr, h] using (ramified_factor m Q hn hg).2
  · simpa only [rootsDenominator, rootEuler, h, ↓reduceIte] using good_factor m p h Q hg

end
end Level23.Artin.CubicFamily
