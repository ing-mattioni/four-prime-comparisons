module
public import Level23.CellArtAbsolute

/-! Exactness on inertia for any Galois number field with a chosen
embedding in the algebraic closure, by factoring through its image. -/
@[expose] public section
open NumberField Level23.Artin
open scoped Classical
namespace Level23.LineB.Tate
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
  [Algebra F Qbar] (Q : Ideal (𝓞 Qbar)) [Q.IsPrime]

theorem inertia_surj :
    (Q.inertia Absolute).map (restriction F Qbar) = (Q.under (𝓞 F)).inertia Gal(F/ℚ) := by
  let f := IsScalarTower.toAlgHom ℚ F Qbar
  let E := f.fieldRange
  let : NumberField E := { to_finiteDimensional := Module.Finite.equiv f.equivFieldRange.toLinearEquiv }
  have : IsGalois ℚ E := .of_algEquiv f.equivFieldRange
  let : Algebra F E := f.equivFieldRange.toAlgHom.toAlgebra
  have : IsScalarTower F E Qbar := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  have he : restriction F Qbar = (restriction F E).comp (restriction E Qbar) :=
    MonoidHom.ext fun g => IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply F E g
  rw [he,← Subgroup.map_map,inertia_absolute E Q,finite_inertia,Ideal.under_under]

end
end Level23.LineB.Tate
