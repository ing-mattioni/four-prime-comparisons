module
public import Level23.FamilyRoots

/-!
# The unramified primes dividing the polynomial discriminant

Write Δ = a²D with D squarefree. At p dividing Δ but not D, reduction
identifies two roots. The remaining label is fixed by Frobenius. The
square class of D decides whether Frobenius exchanges the coincident
labels, by its action on the integral square root of D.
-/

@[expose] public section

open NumberField Polynomial
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section

variable (m : Parameter)
attribute [local instance] Ideal.Quotient.field

private theorem index_odd (p : ℕ) (hp : p ∣ (Δ m).natAbs) : p ≠ 2 := by
  rintro rfl
  obtain ⟨u, hu⟩ := m.property
  have he : Δ m = 1 + 4 * (-6 - 27 * (u : ℤ) - 27 * (u : ℤ) ^ 2) := by
    rw [Δ, hu]
    push_cast
    ring
  omega

private theorem force_fixed {R : Type*} (r : Fin 3 → R) (s : S)
    (h : ¬ ∀ i, r i = r 0) (hc : r 0 = r 1 ∨ r 1 = r 2 ∨ r 2 = r 0)
    (hs : ∀ i j, r i = r j → r (s i) = r (s j)) : ∃ i, s i = i := by
  by_contra hn
  have aux : ∀ u : S, ¬(∃ i, u i = i) →
      (u 0 = 1 ∧ u 1 = 2 ∧ u 2 = 0) ∨ (u 0 = 2 ∧ u 1 = 0 ∧ u 2 = 1) :=
    by decide +kernel
  have h₁ := hs 0 1
  have h₂ := hs 1 2
  have h₃ := hs 2 0
  have hu := aux s hn
  apply h
  rw [Fin.forall_fin_succ]
  simp only [Fin.forall_fin_succ]
  grind

/-- At every prime of repeated reduction Frobenius fixes a label. -/
theorem repeated_fixed (p : ℕ) [Fact p.Prime] (hp : p ∣ (Δ m).natAbs)
    (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q) :
    ∃ i, action m g i = i := by
  apply force_fixed (residue m Q)
  · intro hall
    let R := Ideal.Quotient.mk Q
    have hs := congrArg R (sum m)
    have hq := congrArg R (pair m 0 1 (by decide))
    unfold residue at hall
    rw [map_add, map_add, map_zero, hall 1, hall 2] at hs
    rw [map_add, map_add, map_pow, map_pow, map_mul, map_one, hall 1] at hq
    apply one_ne_zero (α := (𝓞 (L m)) ⧸ Q)
    linear_combination R (r m 0) * hs - hq
  · rw [← Int.natCast_dvd, ← Ideal.mem_span_singleton,
      Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}), ← discr_datum,
      show algebraMap ℤ (𝓞 (L m)) (datum m).F.discr = ((datum m).F.discr : 𝓞 (L m)) by simp,
      (datum m).discr_eq, ← Ideal.Quotient.eq_zero_iff_mem, map_pow] at hp
    have hv := eq_zero_of_pow_eq_zero hp
    change Ideal.Quotient.mk Q ((r m 0 - r m 1) * (r m 1 - r m 2) * (r m 2 - r m 0)) = 0 at hv
    simpa only [residue, map_mul, map_sub, mul_eq_zero, sub_eq_zero, or_assoc] using hv
  · intro i j h
    rw [residue_frob m p Q hg, residue_frob m p Q hg, h]

private theorem square_iff_fix (p : ℕ) [Fact p.Prime] {R : Type*} [Field R] [CharP R p]
    (x : R) (D : ℤ) (hx : x^2 = (D : R)) :
    IsSquare (D : ZMod p) ↔ x^p = x := by
  let j : ZMod p →+* R := ZMod.castHom (m := p) dvd_rfl R
  rw [← Subfield.mem_bot_iff_pow_eq_self R p, ← ZMod.fieldRange_castHom_eq_bot p,
    RingHom.mem_fieldRange]
  constructor
  · rintro ⟨y, hy⟩
    have e : x ^ 2 = (j y) ^ 2 := by
      rw [hx, ← map_intCast j, hy, map_mul, sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
    · exact ⟨y, h.symm⟩
    · exact ⟨-y, by rw [map_neg]; exact h.symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, j.injective ?_⟩
    rw [map_intCast, map_mul, hy, ← sq, hx]

open CubicInduction in
private theorem normalized_fixed_imp_one (x : 𝓞 (L m)) {a : ℤ}
    (ha : (a : L m) * x = d m) {g : Gal(L m/ℚ)} (hf : ∃ i, action m g i = i)
    (hx : g • x = x) : g = 1 := by
  have he : g (x : L m) = (x : L m) := congrArg Subtype.val hx
  have hd : g (d m) = d m := by rw [← ha, map_mul, map_intCast, he]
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
  apply action_injective m
  rw [map_one]
  exact haux _ ((mem_E m g).mp hfix) hf

/-- At the index primes the square class of D detects the identity lift. -/
theorem index_frob_iff {a D : ℤ} (he : a ^ 2 * D = Δ m)
    (p : ℕ) [hp' : Fact p.Prime] (hp : p ∣ (Δ m).natAbs) (hd : ¬ p ∣ D.natAbs)
    (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q) :
    IsSquare (D : ZMod p) ↔ g = 1 := by
  let _ := char_residue p Q
  obtain ⟨x, _, hx, ha, _⟩ := normalized_generator m he
  let R := Ideal.Quotient.mk Q
  have hxr : R x ^ 2 = (D : (𝓞 (L m)) ⧸ Q) := by rw [← map_pow, hx, map_intCast]
  rw [square_iff_fix p (R x) D hxr, ← frob_reduction p Q hg x]
  constructor
  · intro h
    apply normalized_fixed_imp_one m x ha (repeated_fixed m p hp Q hg)
    have hsq : (g • x)^2 = x^2 := by
      have hx' := congrArg (algebraMap (𝓞 (L m)) (L m)) hx
      rw [map_pow, map_intCast] at hx'
      apply IsFractionRing.injective (𝓞 (L m)) (L m)
      rw [map_pow, map_pow]
      change g (x : L m) ^ 2 = (x : L m) ^ 2
      change (x : L m) ^ 2 = (D : L m) at hx'
      rw [← map_pow, hx', map_intCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h₁|h₁
    · exact h₁
    have h2 : (2 : (𝓞 (L m)) ⧸ Q) ≠ 0 := by
      have hn : ¬ p ∣ 2 := fun hh ↦ index_odd m p hp
        ((Nat.prime_dvd_prime_iff_eq hp'.out (by decide : Nat.Prime 2)).mp hh)
      simpa using (mt (CharP.cast_eq_zero_iff ((𝓞 (L m)) ⧸ Q) p 2).mp hn)
    have hz : R x = 0 := by
      refine (mul_eq_zero.mp (show (2 : (𝓞 (L m)) ⧸ Q) * R x = 0 from ?_)).resolve_left h2
      change R (g • x) = R x at h
      rw [h₁, map_neg] at h
      linear_combination -h
    exfalso
    apply hd
    rw [← Int.natCast_dvd, ← Ideal.mem_span_singleton,
      Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}),
      show algebraMap ℤ (𝓞 (L m)) D = (D : 𝓞 (L m)) by simp, ← hx,
      ← Ideal.Quotient.eq_zero_iff_mem, map_pow, hz]
    norm_num
  · rintro rfl
    rw [one_smul]

/-- Euler denominator at a prime dividing the polynomial discriminant
but unramified in the splitting field. -/
theorem index_factor {a D : ℤ} (he : a ^ 2 * D = Δ m) (hs : Squarefree D)
    (p : ℕ) [Fact p.Prime] (hp : p ∣ (Δ m).natAbs) (hd : ¬ p ∣ D.natAbs)
    (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q) :
    HasEuler m Q g (if IsSquare (D : ZMod p) then (1 - X)^2 else 1 - X^2) := by
  have ht := not_ne_iff.mp (mt (ramified_iff_factor m he hs p Q).mp hd)
  have hc := full_factor m Q ht g
  have hiff := index_frob_iff m he p hp hd Q hg
  split
  · rename_i h
    have e : action m g = 1 := by rw [hiff.mp h, map_one]
    rw [e, std_trace, std_det,
      show (Finset.univ.filter (fun i ↦ (1 : S) i = i)).card = 3 by decide] at hc
    convert hc using 1
    norm_num
    ring
  · rename_i h
    have hne : action m g ≠ 1 := fun e ↦ h
      (hiff.mpr (action_injective m (e.trans (map_one _).symm)))
    have aux : ∀ s : S, s ≠ 1 → (∃ i, s i = i) →
        (Finset.univ.filter (fun i ↦ s i = i)).card = 1 := by decide +kernel
    rw [std_trace, std_det, aux _ hne (repeated_fixed m p hp Q hg)] at hc
    simpa [sub_eq_add_neg] using hc

/-- All Euler denominators expressed in terms of arithmetic in the prime field. -/
def explicitEuler (D : ℤ) (p : ℕ) [Fact p.Prime] : ℤ[X] :=
  if p ∣ D.natAbs then 1 - X
  else if p ∣ (Δ m).natAbs then
    if IsSquare (D : ZMod p) then (1 - X)^2 else 1 - X^2
  else rootEuler m p

/-- The arithmetic recipe covers every odd parameter and every prime.
It is independent of the prime above p and of the choice of Frobenius. -/
theorem all_factors_explicit {a D : ℤ} (he : a ^ 2 * D = Δ m) (hs : Squarefree D)
    (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {g : Gal(L m/ℚ)} (hg : IsArithFrobAt ℤ g Q) :
    HasEuler m Q g (explicitEuler m D p) := by
  unfold explicitEuler
  split
  · rename_i h
    exact (ramified_factor m Q ((ramified_iff_factor m he hs p Q).mpr h) hg).2
  · rename_i hd
    split
    · rename_i hp
      exact index_factor m he hs p hp hd Q hg
    · rename_i hp
      exact good_factor m p hp Q hg

end
end Level23.Artin.CubicFamily
