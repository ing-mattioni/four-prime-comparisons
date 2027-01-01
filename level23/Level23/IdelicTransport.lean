module
public import Level23.IdelicProduct
public import Mathlib.RingTheory.ClassGroup.ExtendedHom

/-!
# Changing the realization of the quadratic field

The external class field theory input works over a subfield of ℂ. This
file isolates the transport needed to compare its ideal Euler values with
the actual relative Frobenius values in the cubic splitting field.
-/
@[expose] public section
open NumberField Ideal
open scoped nonZeroDivisors Classical
namespace Level23.Artin.CubicInduction
noncomputable section

variable {F : Type*} [Field F] [NumberField F]

theorem reciprocity_from_character (ψ : Cl →* ℂ)
    (hψ : ∀ U, ψ (UClass U) = chi (relativeFrob U)) :
    ∀ U : FinitePlaceD, oriented (UClass U) = relativeFrob U := by
  apply exact_reciprocity_iff.mpr
  refine ⟨Idelic.classCharacter D ψ, Idelic.unramified D ψ, fun U => ?_⟩
  rw [frobValue_class, hψ]

theorem reciprocity_transport (e : 𝓞 D ≃+* 𝓞 F) (π : Idelic.Place F ≃ FinitePlaceD)
    (hπ : ∀ v, (π v).asIdeal = v.asIdeal.comap e)
    (ψ : ClassGroup (𝓞 F) →* ℂ)
    (hψ : ∀ v : Idelic.Place F,
      ψ (ClassGroup.mk0 (Idelic.prime F v)) = chi (relativeFrob (π v))) :
    ∀ U : FinitePlaceD, oriented (UClass U) = relativeFrob U := by
  apply reciprocity_from_character (ψ.comp (ClassGroup.mulEquiv e).toMonoidHom)
  intro U
  obtain ⟨v,rfl⟩ := π.surjective U
  rw [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    UClass, ClassGroup.mulEquiv_mk0, ← hψ]
  apply congrArg ψ
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change ((π v).asIdeal.map e) = v.asIdeal
  rw [hπ, map_comap_eq_self_of_equiv]

theorem reciprocity_transport_direct (e : 𝓞 F ≃+* 𝓞 D) (π : FinitePlaceD → Idelic.Place F)
    (hπ : ∀ U, (π U).asIdeal = U.asIdeal.comap e)
    (ψ : ClassGroup (𝓞 F) →* ℂ)
    (hψ : ∀ U : FinitePlaceD,
      ψ (ClassGroup.mk0 (Idelic.prime F (π U))) = chi (relativeFrob U)) :
    ∀ U : FinitePlaceD, oriented (UClass U) = relativeFrob U := by
  apply reciprocity_from_character (ψ.comp (ClassGroup.mulEquiv e.symm).toMonoidHom)
  intro U
  rw [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    UClass, ClassGroup.mulEquiv_mk0, ← hψ]
  apply congrArg ψ
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change (U.asIdeal.map e.symm) = (π U).asIdeal
  rw [hπ, Ideal.map_symm]

/-- An arithmetic reciprocity identity on primes determines every local
uniformizer value, including any choice of prime and Frobenius lift. -/
theorem local_oriented_of_reciprocity
    (h : ∀ U : FinitePlaceD, oriented (UClass U) = relativeFrob U)
    (U : FinitePlaceD) (π : (U.adicCompletion D)ˣ)
    (hπ : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Q.LiesOver U.asIdeal] {σ : Gal(K/D)}
    (hσ : IsArithFrobAt (𝓞 D) σ Q) :
    orientedHecke (IdeleClassGroup.ofAdicCompletion (𝓞 D) D U π) = chi (galH σ) := by
  rw [← frobValue_independent orientedHecke_unramified _ _ hπ,
    orientedHecke, frobValue_class, ← relativeFrob_eq U Q hσ, ← h]
  rfl

theorem oriented_unique_of_reciprocity
    (h : ∀ U : FinitePlaceD, oriented (UClass U) = relativeFrob U)
    (ξ : Idelic.C D →ₜ* ℂ) (hξ : Idelic.Unramified D ξ) :
    ξ = orientedHecke ↔ ∀ U, frobValue ξ U = chi (relativeFrob U) := by
  constructor
  · rintro rfl U
    rw [orientedHecke,frobValue_class, ← h]
    rfl
  · intro he
    apply determine_at_two ξ orientedHecke hξ orientedHecke_unramified
    rw [he, orientedHecke, frobValue_class, ← h]
    rfl

end
end Level23.Artin.CubicInduction
