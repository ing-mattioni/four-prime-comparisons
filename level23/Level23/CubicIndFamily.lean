module
public import Level23.CubicIndUnramified

/-!
# Unramified cyclic cubics over quadratic fields

For every odd natural m the polynomial X³ − X − m has no rational root.
Its discriminant is negative, so its splitting field has degree six.
A triple collision of its integral roots is impossible in every residue
characteristic. The resulting cyclic cubic extension of ℚ(√(4 − 27m²))
is therefore everywhere unramified. No squarefreeness is required.

The root labelling and discriminant computations generalize those of
Level23.IntegralRoots and Level23.Cubic (see NOTICE and LICENSE).
-/

@[expose] public section
open NumberField Polynomial IntermediateField
namespace Level23.Artin.CubicFamily
noncomputable section

abbrev Parameter := {m : ℕ // Odd m}
variable (m : Parameter)

def poly : ℚ[X] := X ^ 3 - X - C (m.val : ℚ)
def discriminant : ℚ := 4 - 27 * (m.val : ℚ) ^ 2

theorem deg : (poly m).natDegree = 3 := by unfold poly; compute_degree!

theorem discriminant_neg : discriminant m < 0 := by
  have hp : (1 : ℚ) ≤ m.val := by exact_mod_cast m.property.pos
  unfold discriminant
  nlinarith

private theorem cubic_even (x : ℤ) : Even (x ^ 3 - x) := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨4*k^3-k, by ring⟩
  · exact ⟨4*k^3+6*k^2+2*k, by ring⟩

/-- A rational root would be an integer and would make m even. -/
theorem irreducible : Irreducible (poly m) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by simp [deg])
  intro x hx
  have he : x ^ 3 - x - (m.val : ℚ) = 0 := by simpa [poly, IsRoot] using hx
  have hi : IsIntegral ℤ x := by
    refine ⟨X ^ 3 - X - C (m.val : ℤ), ?_, by simpa using he⟩
    rw [sub_sub]
    apply monic_X_pow_sub
    compute_degree!
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  rw [← hk] at he
  have he' : k ^ 3 - k = (m.val : ℤ) := by
    exact_mod_cast (sub_eq_zero.mp (show (k : ℚ) ^ 3 - k - (m.val : ℚ) = 0 by simpa using he))
  apply Nat.not_even_iff_odd.mpr m.property
  rw [← Int.even_coe_nat, ← he']
  exact cubic_even k

abbrev L := (poly m).SplittingField

instance number : NumberField (L m) := NumberField.of_module_finite ℚ (L m)
instance galois : IsGalois ℚ (L m) :=
  IsGalois.of_separable_splitting_field (irreducible m).separable

theorem card3 : Fintype.card ((poly m).rootSet ℂ) = 3 := by
  rw [card_rootSet_eq_natDegree (irreducible m).separable (IsAlgClosed.splits _), deg]

instance complexSplits : Fact (((poly m).map (algebraMap ℚ ℂ)).Splits) := Polynomial.Gal.splits_ℚ_ℂ

def label : (poly m).rootSet ℂ ≃ Fin 3 := Fintype.equivFinOfCardEq (card3 m)
def action : Gal(L m/ℚ) →* S :=
  (label m).permCongrHom.toMonoidHom.comp (Gal.galActionHom (poly m) ℂ)

theorem action_injective : Function.Injective (action m) :=
  (label m).permCongr.injective.comp (Gal.galActionHom_injective (poly m) ℂ)

def labels : Fin 3 ≃ (poly m).rootSet (L m) :=
  (label m).symm.trans (Gal.rootsEquivRootsAux (poly m) ℂ).symm

theorem equation (i : Fin 3) :
    (labels m i : L m) ^ 3 - (labels m i : L m) - (m.val : L m) = 0 := by
  simpa [poly] using (mem_rootSet.mp (labels m i).property).2

def r (i : Fin 3) : 𝓞 (L m) :=
  ⟨labels m i, X ^ 3 - X - C (m.val : ℤ),
    by rw [sub_sub]; apply monic_X_pow_sub; compute_degree!,
    by simpa using equation m i⟩

theorem r_inj : Function.Injective (r m) := by
  intro i j h
  exact (labels m).injective (Subtype.ext (congrArg (fun x : 𝓞 (L m) ↦ (x : L m)) h))

theorem r_action (g : Gal(L m/ℚ)) (i : Fin 3) : r m (action m g i) = g • r m i := by
  apply Subtype.ext
  change (labels m (label m (Gal.galActionHom (poly m) ℂ g ((label m).symm i))) : L m) =
    g (labels m i)
  simp only [labels, Equiv.trans_apply, Equiv.symm_apply_apply]
  have aux (σ : (poly m).Gal) (x : (poly m).rootSet ℂ) :
      (Gal.rootsEquivRootsAux (poly m) ℂ).symm (Gal.galActionHom (poly m) ℂ σ x) =
        σ • (Gal.rootsEquivRootsAux (poly m) ℂ).symm x :=
    (Gal.rootsEquivRootsAux (poly m) ℂ).symm_apply_apply _
  exact congrArg (fun x : (poly m).rootSet (L m) ↦ (x : L m)) (aux g ((label m).symm i))

theorem equation_int (i : Fin 3) : r m i ^ 3 - r m i - (m.val : 𝓞 (L m)) = 0 := by
  apply IsFractionRing.injective (𝓞 (L m)) (L m)
  rw [map_sub, map_sub, map_pow, map_natCast, map_zero]
  exact equation m i

theorem pair (i j : Fin 3) (hne : i ≠ j) :
    r m i ^ 2 + r m i * r m j + r m j ^ 2 = 1 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ((r_inj m).ne hne))
  linear_combination equation_int m i - equation_int m j

theorem sum : r m 0 + r m 1 + r m 2 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ((r_inj m).ne (show (1 : Fin 3) ≠ 2 by decide)))
  linear_combination pair m 0 1 (by decide) - pair m 0 2 (by decide)

/-- The square root of the discriminant inside the splitting field. -/
def d : L m := ((r m 0 - r m 1) * (r m 1 - r m 2) * (r m 2 - r m 0) : 𝓞 (L m))

theorem d_sq : d m ^ 2 = algebraMap ℚ (L m) (discriminant m) := by
  have h := pair m 0 1 (by decide)
  have hc : r m 2 = -r m 0 - r m 1 := by linear_combination sum m
  have ht : r m 0 * r m 1 * (r m 0 + r m 1) = -(m.val : 𝓞 (L m)) := by
    linear_combination r m 0 * h - equation_int m 0
  have hw (a b : 𝓞 (L m)) :
      ((a-b)*(b-(-a-b))*((-a-b)-a))^2 =
        4*(a^2+a*b+b^2)^3 - 27*(a*b*(a+b))^2 := by ring
  have hD : ((r m 0 - r m 1) * (r m 1 - r m 2) * (r m 2 - r m 0)) ^ 2 =
      4 - 27 * (m.val : 𝓞 (L m)) ^ 2 := by
    rw [hc, hw, h, ht, neg_sq, one_pow, mul_one]
  simpa only [d, discriminant, map_pow, map_sub, map_mul, map_ofNat, map_natCast] using!
    congrArg (algebraMap (𝓞 (L m)) (L m)) hD

def E : IntermediateField ℚ (L m) := IntermediateField.adjoin ℚ {d m}

theorem quadratic : Module.finrank ℚ (E m) = 2 := by
  have hi : Irreducible (X ^ 2 - C (discriminant m)) :=
    X_pow_sub_C_irreducible_of_prime (by decide) (fun x ↦ ne_of_gt
      (lt_of_lt_of_le (discriminant_neg m) (sq_nonneg x)))
  have he : aeval (d m) (X ^ 2 - C (discriminant m)) = 0 := by simp [d_sq]
  have hm := minpoly.eq_of_irreducible_of_monic hi he (monic_X_pow_sub_C _ (by decide))
  rw [E, IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ (d m)), ← hm]
  compute_degree!

theorem degree : Module.finrank ℚ (L m) = 6 := by
  have hle : Module.finrank ℚ (L m) ≤ 6 := by
    rw [← IsGalois.card_aut_eq_finrank]
    have h := Nat.card_le_card_of_injective (action m) (action_injective m)
    rw [Nat.card_eq_fintype_card (α := S), Fintype.card_perm, Fintype.card_fin] at h
    exact h
  have h2 := Module.finrank_mul_finrank ℚ (E m) (L m)
  rw [quadratic] at h2
  let x := (labels m 0 : L m)
  have hx : aeval x (poly m) = 0 := (mem_rootSet.mp (labels m 0).property).2
  have hm : (poly m).Monic := by
    rw [poly, sub_sub]
    apply monic_X_pow_sub
    compute_degree!
  have h3 := Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ {x}) (L m)
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ x),
    ← minpoly.eq_of_irreducible_of_monic (irreducible m) hx hm, deg] at h3
  have hp := Module.finrank_pos (R := ℚ) (M := L m)
  omega

theorem action_bijective : Function.Bijective (action m) := by
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨action_injective m, ?_⟩
  rw [IsGalois.card_aut_eq_finrank, degree, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  rfl

theorem action_surjective : Function.Surjective (action m) := (action_bijective m).2

theorem cubic : Module.finrank (E m) (L m) = 3 := by
  have h := Module.finrank_mul_finrank ℚ (E m) (L m)
  rw [quadratic, degree] at h
  omega

theorem cyclic : IsCyclic Gal(L m/E m) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank (E m) (L m)).trans (cubic m))

open CubicInduction in
theorem mem_E (g : Gal(L m/ℚ)) : g ∈ (E m).fixingSubgroup ↔
    action m g = 1 ∨ action m g = rot ∨ action m g = rot * rot := by
  have aux : ∀ s : S, s ^ 3 = 1 ↔ s = 1 ∨ s = rot ∨ s = rot * rot := by decide +kernel
  rw [← aux]
  constructor
  · intro hg
    have hc := pow_card_eq_one' (x := (⟨g, hg⟩ : (E m).fixingSubgroup))
    rw [IsGalois.card_fixingSubgroup_eq_finrank, cubic] at hc
    have h3 : g ^ 3 = 1 := congrArg Subtype.val hc
    rw [← map_pow, h3, map_one]
  intro hs
  have h3 : g ^ 3 = 1 := (action_injective m) (by rw [map_pow, hs, map_one])
  have hd : g (d m) = d m := by
    have hsq : g (d m) ^ 2 = d m ^ 2 := by rw [← map_pow, d_sq, g.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · exact h
    · have hhh : g (g (g (d m))) = d m := by
        change (g ^ 3) (d m) = d m
        rw [h3]
        rfl
      rw [h, map_neg, h, neg_neg] at hhh
      exact hhh
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  exact IntermediateField.adjoin_induction (motive := fun z _ ↦ g z = z) ℚ
    (by simpa using hd) (fun u ↦ g.commutes u)
    (fun z w _ _ hz hw ↦ by rw [map_add, hz, hw])
    (fun z _ hz ↦ by rw [map_inv₀, hz])
    (fun z w _ _ hz hw ↦ by rw [map_mul, hz, hw]) hy

attribute [local instance] Ideal.Quotient.field

/-- A three-cycle would identify all three residues. The root sum and pair
identity would then give 3x = 0 and 3x² = 1, an impossibility even at 3. -/
theorem inertia_fixed (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    (g : Gal(L m/ℚ)) (hg : g ∈ Q.inertia Gal(L m/ℚ)) : ∃ i, action m g i = i := by
  let R := Ideal.Quotient.mk Q
  have ha (i : Fin 3) : R (r m (action m g i)) = R (r m i) := by
    rw [r_action, Ideal.Quotient.eq]
    exact hg (r m i)
  by_contra hn
  have aux : ∀ s : S, ¬ (∃ i, s i = i) → ∀ i j, i = j ∨ s i = j ∨ s j = i := by
    decide +kernel
  have hall (i : Fin 3) : R (r m i) = R (r m 0) := by
    rcases aux _ hn i 0 with h|h|h
    · rw [h]
    · exact (ha i).symm.trans (by rw [h])
    · exact (by rw [← h, ha])
  have hs := congrArg R (sum m)
  have hp := congrArg R (pair m 0 1 (by decide))
  rw [map_add, map_add, map_zero, hall 1, hall 2] at hs
  rw [map_add, map_add, map_pow, map_pow, map_mul, map_one, hall 1] at hp
  apply one_ne_zero (α := (𝓞 (L m)) ⧸ Q)
  linear_combination R (r m 0) * hs - hp

theorem everywhere_unramified :
    Algebra.Unramified (𝓞 (E m)) (𝓞 (L m)) ∧ IsUnramifiedAtInfinitePlaces (E m) (L m) :=
  unramified_of_fixed_letters (E m) (cubic m) (action m) (action_injective m)
    (fun Q _ ↦ inertia_fixed m Q)

end
end Level23.Artin.CubicFamily
