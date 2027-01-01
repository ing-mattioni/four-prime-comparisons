module
public import Level23.CubicIndFamily
public import Level23.CubicSquareclasses
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Infinitely many nonisomorphic quadratic base fields

The quotient is by actual ℚ-algebra isomorphism of the quadratic fields.
Arbitrarily many inequivalent discriminant squareclasses suffice to prove
infinitude of this quotient. We then extract a single infinite family.
-/

@[expose] public section

open NumberField IntermediateField
namespace Level23.Artin.CubicFamily
noncomputable section

/-- The discriminant square root, as an element of the quadratic field itself. -/
def generator (m : Parameter) : E m :=
  ⟨d m, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩

theorem generator_sq (m : Parameter) :
    generator m ^ 2 = algebraMap ℚ (E m) (discriminant m) := by
  apply Subtype.ext
  exact d_sq m

/-- All the quadratic fields are imaginary. -/
theorem imaginary (m : Parameter) : NumberField.IsTotallyComplex (E m) := by
  refine ⟨fun v ↦ InfinitePlace.not_isReal_iff_isComplex.mp ?_⟩
  intro hv
  let φ := InfinitePlace.embedding_of_isReal hv
  have he : φ (generator m) ^ 2 = (discriminant m : ℝ) := by
    rw [← map_pow, generator_sq]
    simp
  have hn : (discriminant m : ℝ) < 0 := by exact_mod_cast discriminant_neg m
  exact (not_lt.mpr (sq_nonneg _)) (he ▸ hn : φ (generator m) ^ 2 < 0)

theorem square_of_equiv (m n : Parameter) (e : E m ≃ₐ[ℚ] E n) :
    IsSquare (discriminant m * discriminant n) := by
  apply CubicSquareclasses.isSquare_mul_of_quadratic (quadratic n)
    (discriminant_neg m) (discriminant_neg n) (e (generator m)) (generator n)
  · rw [← map_pow, generator_sq, e.commutes]
  · exact generator_sq n

/-- Two parameters are equivalent precisely when their quadratic fields are
isomorphic over ℚ. -/
def iso : Setoid Parameter where
  r m n := Nonempty (E m ≃ₐ[ℚ] E n)
  iseqv := ⟨fun _ ↦ ⟨AlgEquiv.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

theorem arbitrarily_many (N : ℕ) :
    ∃ f : Fin N → Parameter, ∀ i j, i ≠ j → ¬ Nonempty (E (f i) ≃ₐ[ℚ] E (f j)) := by
  obtain ⟨f, ho, hd⟩ := CubicSquareclasses.family N
  refine ⟨fun i ↦ ⟨f i, ho i⟩, ?_⟩
  rintro i j hij ⟨e⟩
  exact hd i j hij (square_of_equiv _ _ e)

theorem infinite_quadratic_fields : Infinite (Quotient iso) := by
  by_contra hf
  have : Finite (Quotient iso) := not_infinite_iff_finite.mp hf
  obtain ⟨f, h⟩ := arbitrarily_many (Nat.card (Quotient iso) + 1)
  have hin : Function.Injective (fun i ↦ Quotient.mk iso (f i)) := by
    intro i j he
    by_contra hij
    exact h i j hij (Quotient.exact he)
  have hc := Nat.card_le_card_of_injective _ hin
  rw [Nat.card_fin] at hc
  omega

/-- Infinitely many pairwise nonisomorphic quadratic fields, each equipped
with a cyclic cubic extension unramified at every place. -/
theorem infinite_family :
    ∃ f : ℕ → Parameter,
      (∀ i j, i ≠ j → ¬ Nonempty (E (f i) ≃ₐ[ℚ] E (f j))) ∧
      ∀ i, NumberField.IsTotallyComplex (E (f i)) ∧ Module.finrank ℚ (E (f i)) = 2 ∧
        Module.finrank (E (f i)) (L (f i)) = 3 ∧ IsGalois (E (f i)) (L (f i)) ∧
        IsCyclic Gal(L (f i)/E (f i)) ∧
        Algebra.Unramified (𝓞 (E (f i))) (𝓞 (L (f i))) ∧
        IsUnramifiedAtInfinitePlaces (E (f i)) (L (f i)) := by
  let := infinite_quadratic_fields
  let j := Infinite.natEmbedding (Quotient iso)
  refine ⟨fun i ↦ (j i).out, ?_, fun _ ↦ ⟨imaginary _, quadratic _, cubic _,
    inferInstance, cyclic _, everywhere_unramified _⟩⟩
  intro i k hik he
  have hh : Quotient.mk iso (j i).out = Quotient.mk iso (j k).out := Quotient.sound he
  rw [Quotient.out_eq, Quotient.out_eq] at hh
  exact hik (j.injective hh)

/-- A square root of a rational number in the splitting field already
lies in its quadratic subfield, since the relative Galois group has odd order. -/
theorem mem_E_of_square (n : Parameter) {x : L n} {a : ℚ}
    (hx : x ^ 2 = algebraMap ℚ (L n) a) : x ∈ E n := by
  rw [← IsGalois.fixedField_fixingSubgroup (E n), IntermediateField.mem_fixedField_iff]
  intro g hg
  have hc := pow_card_eq_one' (x := (⟨g, hg⟩ : (E n).fixingSubgroup))
  rw [IsGalois.card_fixingSubgroup_eq_finrank, cubic] at hc
  have h3 : g ^ 3 = 1 := congrArg Subtype.val hc
  have hs : g x ^ 2 = x ^ 2 := by rw [← map_pow, hx, g.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · exact h
  · have hhh : g (g (g x)) = x := by
      change (g ^ 3) x = x
      rw [h3]
      rfl
    rw [h, map_neg, h, neg_neg] at hhh
    exact hhh

theorem equiv_of_splitting_equiv (m n : Parameter) (e : L m ≃ₐ[ℚ] L n) :
    Nonempty (E m ≃ₐ[ℚ] E n) := by
  have he : (E m).map e.toAlgHom ≤ E n := by
    rw [show E m = IntermediateField.adjoin ℚ {d m} from rfl, IntermediateField.adjoin_map,
      Set.image_singleton, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    apply mem_E_of_square n (a := discriminant m)
    rw [← map_pow, d_sq, e.toAlgHom.commutes]
  have h : (E m).map e.toAlgHom = E n := by
    apply IntermediateField.eq_of_le_of_finrank_eq he
    rw [← ((E m).equivMap e.toAlgHom).toLinearEquiv.finrank_eq, quadratic, quadratic]
  rw [← h]
  exact ⟨(E m).equivMap e.toAlgHom⟩

/-- The same sequence distinguishes both the degree-two and the degree-six fields. -/
theorem infinite_towers :
    ∃ f : ℕ → Parameter, ∀ i j, i ≠ j →
      ¬ Nonempty (E (f i) ≃ₐ[ℚ] E (f j)) ∧ ¬ Nonempty (L (f i) ≃ₐ[ℚ] L (f j)) := by
  obtain ⟨f, h, _⟩ := infinite_family
  exact ⟨f, fun i j hij ↦ ⟨h i j hij, fun ⟨e⟩ ↦
    h i j hij (equiv_of_splitting_equiv _ _ e)⟩⟩

end
end Level23.Artin.CubicFamily
