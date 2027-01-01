module
public import Level23.ConductorSplitting
public import Level23.SymmetricInduction
public import Level23.CubicIndUnramified
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Induction from the discriminant field for every negative irreducible monic cubic

The quadratic field is generated inside the actual splitting field by the
Vandermonde product of the three integral roots. Its fixing subgroup is
the inverse image of the alternating group. Neither the induction theorem
nor oddness requires a squarefree discriminant. With squarefreeness, we
also obtain the conductor and an everywhere unramified cyclic cubic tower.
-/

@[expose] public section

open NumberField IntermediateField Representation Level23.Monomial
open scoped ComplexConjugate
namespace Level23.Artin
noncomputable section

namespace CubicDatum

variable {L : Type*} [Field L] [NumberField L] (T : CubicDatum L)

/-- A chosen square root of the polynomial discriminant in the splitting field. -/
def discriminantRoot : L := T.vandermonde

theorem discriminantRoot_sq : T.discriminantRoot ^ 2 = (T.F.discr : L) := by
  simpa only [discriminantRoot, map_pow, map_intCast] using!
    congrArg (algebraMap (𝓞 L) L) T.discr_eq.symm

def discriminantField : IntermediateField ℚ L :=
  IntermediateField.adjoin ℚ {T.discriminantRoot}

open Polynomial in
theorem discriminantField_quadratic (hn : T.F.discr < 0) :
    Module.finrank ℚ T.discriminantField = 2 := by
  have hi : Irreducible (X ^ 2 - C (T.F.discr : ℚ)) :=
    X_pow_sub_C_irreducible_of_prime (by decide) (fun x ↦ ne_of_gt
      (lt_of_lt_of_le (by exact_mod_cast hn) (sq_nonneg x)))
  have he : aeval T.discriminantRoot (X ^ 2 - C (T.F.discr : ℚ)) = 0 := by
    simp [discriminantRoot_sq]
  have hm := minpoly.eq_of_irreducible_of_monic hi he (monic_X_pow_sub_C _ (by decide))
  rw [discriminantField, IntermediateField.adjoin.finrank
    (IsIntegral.of_finite ℚ T.discriminantRoot), ← hm]
  compute_degree!

theorem discriminantField_imaginary (hn : T.F.discr < 0) :
    NumberField.IsTotallyComplex T.discriminantField := by
  let x : T.discriminantField :=
    ⟨T.discriminantRoot, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have hx : x ^ 2 = (T.F.discr : T.discriminantField) := by
    apply T.discriminantField.val.injective
    rw [map_pow, map_intCast]
    exact T.discriminantRoot_sq
  refine ⟨fun v ↦ InfinitePlace.not_isReal_iff_isComplex.mp ?_⟩
  intro hv
  let φ := InfinitePlace.embedding_of_isReal hv
  have he := congrArg φ hx
  rw [map_pow, map_intCast] at he
  exact absurd he (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hn) (sq_nonneg _)))

variable [IsGalois ℚ L]

theorem discriminantField_cubic (hn : T.F.discr < 0) (hb : Function.Bijective T.σ) :
    Module.finrank T.discriminantField L = 3 := by
  have h := Module.finrank_mul_finrank ℚ T.discriminantField L
  rw [T.discriminantField_quadratic hn, ← IsGalois.card_aut_eq_finrank ℚ L,
    Nat.card_congr (Equiv.ofBijective T.σ hb), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin] at h
  change 2 * Module.finrank T.discriminantField L = 6 at h
  omega

theorem discriminantField_cyclic (hn : T.F.discr < 0) (hb : Function.Bijective T.σ) :
    IsCyclic Gal(L/T.discriminantField) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank T.discriminantField L).trans
    (T.discriminantField_cubic hn hb))

open CubicInduction in
/-- The order-three subgroup used in induction fixes precisely the
discriminant field. This identification takes place inside Gal(L/ℚ). -/
theorem discriminantField_fixing (hn : T.F.discr < 0) (hb : Function.Bijective T.σ) :
    T.discriminantField.fixingSubgroup = SymmetricInduction.alternating T.σ := by
  ext g
  have aux : ∀ s : S, s ^ 3 = 1 ↔ s = 1 ∨ s = rot ∨ s = rot * rot := by decide +kernel
  rw [SymmetricInduction.mem, ← aux]
  constructor
  · intro hg
    have hc := pow_card_eq_one' (x := (⟨g, hg⟩ : T.discriminantField.fixingSubgroup))
    rw [IsGalois.card_fixingSubgroup_eq_finrank, T.discriminantField_cubic hn hb] at hc
    have h3 : g ^ 3 = 1 := congrArg Subtype.val hc
    rw [← map_pow, h3, map_one]
  intro hs
  have h3 : g ^ 3 = 1 := T.faithful (by rw [map_pow, hs, map_one])
  have hd : g T.discriminantRoot = T.discriminantRoot := by
    have hsq : g T.discriminantRoot ^ 2 = T.discriminantRoot ^ 2 := by
      rw [← map_pow, T.discriminantRoot_sq, map_intCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · exact h
    · have hhh : g (g (g T.discriminantRoot)) = T.discriminantRoot := by
        change (g ^ 3) T.discriminantRoot = T.discriminantRoot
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

private theorem character_injective {H : Type*} [Group H] (hH : Nat.card H = 3)
    {ψ : H →* ℂ} (hψ : orderOf ψ = 3) : Function.Injective ψ := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro g h he
  by_contra hn
  have hn' : g * h⁻¹ ≠ 1 := fun e ↦ hn (mul_inv_eq_one.mp e)
  have he' : ψ (g * h⁻¹) = 1 := by rw [map_mul, he, ← map_mul, mul_inv_cancel, map_one]
  have htriv : ψ = 1 := by
    ext x
    obtain ⟨n, rfl⟩ := mem_powers_of_prime_card (g' := x) hH hn'
    rw [map_pow, he', one_pow, MonoidHom.one_apply]
  rw [htriv, orderOf_one] at hψ
  contradiction

theorem discriminantField_induced (hn : T.F.discr < 0) (hb : Function.Bijective T.σ) :
    ∃ ψ : T.discriminantField.fixingSubgroup →* ℂ, orderOf ψ = 3 ∧ Function.Injective ψ ∧
      Nonempty ((ind T.discriminantField.fixingSubgroup.subtype (line ψ)).Equiv
        (complexStd T.σ)) := by
  have hcard := (IsGalois.card_fixingSubgroup_eq_finrank T.discriminantField).trans
    (T.discriminantField_cubic hn hb)
  rw [T.discriminantField_fixing hn hb] at hcard ⊢
  obtain ⟨ψ, hp, he⟩ := (SymmetricInduction.classify T.σ hb.2).2.2
  exact ⟨ψ, hp, character_injective hcard hp, he⟩

/-- Under squarefreeness, inertia fixes a root label at every finite
place, hence the relative cyclic cubic extension is unramified everywhere. -/
theorem discriminantField_unramified (hn : T.F.discr < 0) (hb : Function.Bijective T.σ)
    (hs : Squarefree T.F.discr) :
    Algebra.Unramified (𝓞 T.discriminantField) (𝓞 L) ∧
      IsUnramifiedAtInfinitePlaces T.discriminantField L := by
  apply unramified_of_fixed_letters T.discriminantField (T.discriminantField_cubic hn hb)
    T.σ T.faithful
  intro Q hQ g hg
  let p := (Q.under ℤ).absNorm
  have hp : Fact p.Prime := ⟨Nat.absNorm_under_prime Q⟩
  have hQp : Q.LiesOver (Ideal.span {(p : ℤ)}) := Int.liesOver_span_absNorm Q
  obtain ⟨i, hi⟩ := T.inertia_fixes_label hs p Q
  exact ⟨i, hi g hg⟩

/-- Intrinsic induction data on the actual field, independent of any
squarefreeness assumption. -/
structure OddInducedStructure : Prop where
  full : Function.Bijective T.σ
  square : T.discriminantRoot ^ 2 = (T.F.discr : L)
  imaginary : NumberField.IsTotallyComplex T.discriminantField
  quadratic : Module.finrank ℚ T.discriminantField = 2
  cubic : Module.finrank T.discriminantField L = 3
  cyclic : IsCyclic Gal(L/T.discriminantField)
  index : T.discriminantField.fixingSubgroup.index = 2
  simple : (complexStd T.σ).IsIrreducible
  odd : ∀ (τ : L →+* ℂ) (c : Gal(L/ℚ)), (∀ x, τ (c x) = conj (τ x)) →
    LinearMap.trace ℂ _ (complexStd T.σ c) = 0 ∧ LinearMap.det (complexStd T.σ c) = -1
  induced : ∃ ψ : T.discriminantField.fixingSubgroup →* ℂ,
    orderOf ψ = 3 ∧ Function.Injective ψ ∧
    Nonempty ((ind T.discriminantField.fixingSubgroup.subtype (line ψ)).Equiv
      (complexStd T.σ))

theorem oddInducedStructure (hn : T.F.discr < 0) (hb : Function.Bijective T.σ) :
    T.OddInducedStructure := by
  refine ⟨hb, T.discriminantRoot_sq, T.discriminantField_imaginary hn,
    T.discriminantField_quadratic hn, T.discriminantField_cubic hn hb,
    T.discriminantField_cyclic hn hb, ?_, complexStd_irreducible _ hb.2,
    T.odd hn, T.discriminantField_induced hn hb⟩
  rw [T.discriminantField_fixing hn hb]
  exact SymmetricInduction.index _ hb.2

end CubicDatum

attribute [local instance] cubicNumberField

/-- Start with just a monic integral cubic irreducible over ℚ and of negative
discriminant. Squarefreeness occurs only in the final conditional conclusion. -/
theorem all_negative_cubics (F : Cubic ℤ) (ha : F.a = 1)
    (h : Irreducible (rationalCubic F)) (hn : F.discr < 0) :
    let _ : IsGalois ℚ (cubicExtension F) := IsGalois.of_separable_splitting_field h.separable
    ∃ T : CubicDatum (cubicExtension F), T.F = F ∧ T.OddInducedStructure ∧
      (Squarefree F.discr → IsArtinConductor (complexStd T.σ) F.discr.natAbs ∧
        Algebra.Unramified (𝓞 T.discriminantField) (𝓞 (cubicExtension F)) ∧
        IsUnramifiedAtInfinitePlaces T.discriminantField (cubicExtension F)) := by
  let _ : IsGalois ℚ (cubicExtension F) := IsGalois.of_separable_splitting_field h.separable
  obtain ⟨T, hT⟩ := exists_cubicDatum F ha h
  have hb := cubic_symmetric_group F ha h hn T hT
  have hn' : T.F.discr < 0 := by rwa [hT]
  refine ⟨T, hT, T.oddInducedStructure hn' hb, fun hs ↦ ⟨?_, ?_⟩⟩
  · simpa only [hT] using T.conductor (by rwa [hT])
  · exact T.discriminantField_unramified hn' hb (by rwa [hT])

end
end Level23.Artin
