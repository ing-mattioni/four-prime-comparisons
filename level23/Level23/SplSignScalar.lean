module
public import Level23.SplSignBase

/-! Characteristic polynomial of the sign character on a fixed space.
The formula also covers the zero-dimensional space. -/
@[expose] public section
open NumberField Polynomial
open scoped Classical ComplexConjugate
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open Geom

variable (m : Parameter)

theorem scalar_charpoly {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (a : ℂ) : (a • (1 : Module.End ℂ U)).charpoly =
      (X - C a)^Module.finrank ℂ U := by
  have he := LinearMap.charpoly_sub_smul (0 : Module.End ℂ U) (-a)
  simpa [sub_eq_add_neg] using he

theorem scalar_reverse (a : ℂ) : (X - C a).reverse = 1 - C a * X := by
  rw [reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one]

theorem sign_restrict (g : Gal(L m/ℚ)) (H : Subgroup Gal(L m/ℚ)) :
    ∃ h : ∀ x ∈ LocalFixed (signRep m) H, signRep m g x ∈ LocalFixed (signRep m) H,
      ((signRep m g).restrict h).charpoly =
        (X - C (LinearMap.det (rep m g))) ^ Module.finrank ℂ (LocalFixed (signRep m) H) := by
  let h : ∀ x ∈ LocalFixed (signRep m) H, signRep m g x ∈ LocalFixed (signRep m) H :=
    fun x hx => Submodule.smul_mem _ (LinearMap.det (rep m g)) hx
  have he : (signRep m g).restrict h = LinearMap.det (rep m g) • 1 :=
    LinearMap.ext fun _ => Subtype.ext rfl
  exact ⟨h,by rw [he,scalar_charpoly]⟩

theorem sign_parity (ι : L m →ₐ[ℚ] ℂ) :
    ∃ c : Gal(L m/ℚ), (∀ x, ι (c x) = conj (ι x)) ∧ (signRep m c).charpoly = X+1 := by
  obtain ⟨c,hc⟩ := conjugation_exists m ι
  refine ⟨c,hc,?_⟩
  have he : signRep m c = LinearMap.det (rep m c) • 1 := LinearMap.ext fun _ => rfl
  rw [he,scalar_charpoly,(odd m ι.toRingHom c hc).2,Module.finrank_self,pow_one,map_neg,map_one,sub_neg_eq_add]

end
end Level23.Artin.CubicFamily.Split
