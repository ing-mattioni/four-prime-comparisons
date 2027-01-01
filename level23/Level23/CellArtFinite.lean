module
public import Level23.CellArtCyclotomic

/-! Exactness on inertia for finite Galois towers over the rationals. -/
@[expose] public section
open NumberField Level23.Artin
open scoped Classical nonZeroDivisors
namespace Level23.LineB.Tate
noncomputable section

variable (F E : Type) [Field F] [NumberField F] [IsGalois ℚ F]
  [Field E] [CharZero E] [Algebra F E]

abbrev restriction : Gal(E/ℚ) →* Gal(F/ℚ) := AlgEquiv.restrictNormalHom F

theorem on_integers (g : Gal(E/ℚ)) (x : 𝓞 F) :
    algebraMap (𝓞 F) (𝓞 E) (restriction F E g • x) = g • algebraMap (𝓞 F) (𝓞 E) x := by
  apply RingOfIntegers.ext
  exact AlgEquiv.restrictNormal_commutes g F x

theorem descend (Q : Ideal (𝓞 E)) (d : ℕ) {g : Gal(E/ℚ)}
    (hg : ∀ x : 𝓞 E, g • x - x^d ∈ Q) :
    ∀ x : 𝓞 F, restriction F E g • x - x^d ∈ Q.under (𝓞 F) := by
  intro x
  rw [Ideal.mem_under,map_sub,map_pow,on_integers]
  exact hg _

variable [NumberField E] [IsGalois ℚ E]

theorem finite_inertia (Q : Ideal (𝓞 E)) [Q.IsPrime] :
    (Q.inertia Gal(E/ℚ)).map (restriction F E) = (Q.under (𝓞 F)).inertia Gal(F/ℚ) := by
  let H := fixingSubgroup Gal(E/ℚ) (Set.range (algebraMap (𝓞 F) (𝓞 E)))
  have : IsGaloisGroup H (𝓞 F) (𝓞 E) :=
    IsGaloisGroup.of_isScalarTower Gal(E/ℚ) ℤ (𝓞 E) (𝓞 F)
  refine Ideal.map_inertia_of_surjective (restriction F E) H _ Q
    (AlgEquiv.restrictNormalHom_surjective E) ?_ (on_integers F E)
  intro g hg
  have he : (restriction F E g).toRingHom = RingHom.id F := by
    apply IsLocalization.ringHom_ext (𝓞 F)⁰
    ext x
    have hh : g • algebraMap (𝓞 F) (𝓞 E) x = algebraMap (𝓞 F) (𝓞 E) x :=
      hg ⟨_,x,rfl⟩
    rw [← on_integers] at hh
    exact congrArg (algebraMap (𝓞 F) F)
      (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E) hh)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun he x

end
end Level23.LineB.Tate
