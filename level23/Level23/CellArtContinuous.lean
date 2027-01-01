module
public import Level23.CellArtTheorem
public import Mathlib.NumberTheory.Padics.Complex

/-! Continuity for all twists, with the actual ℓ-adic topology of
the scalar field and any endomorphism topology with continuous scalars. -/
@[expose] public section
open NumberField Module Level23.Artin
open scoped Classical
namespace Level23.LineB.Tate
noncomputable section

open Corner
local notation "Qbar" => AlgebraicClosure ℚ
variable (ℓ j : ℕ) [Fact ℓ.Prime]

theorem padicMap_continuous : Continuous (padicMap ℓ : ℤ_[ℓ] → PadicAlgCl ℓ) := by
  have hc : Continuous (algebraMap ℤ_[ℓ] ℚ_[ℓ]) := continuous_subtype_val
  exact (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp hc

theorem scalar_continuous : Continuous (power ℓ j (padicMap ℓ) : Absolute → PadicAlgCl ℓ) := by
  have hc := (padicMap_continuous ℓ).comp (Units.continuous_val.comp (cyclo_continuous ℓ))
  convert hc.pow j using 1
  funext g
  rw [power,MonoidHom.pow_apply]
  rfl

variable (F E : IntermediateField ℚ Qbar) [NumberField F] [NumberField E] [IsGalois ℚ F]
  {Y : Type*} [Fintype Y] [DecidableEq Y] {σ : Gal(F/ℚ) →* Equiv.Perm Y}
  (P : Piece σ E) (ι : E →+* PadicAlgCl ℓ)

omit [NumberField E] in
theorem adic_continuous [TopologicalSpace (End (PadicAlgCl ℓ) (P.extend ι).image)]
    [ContinuousSMul (PadicAlgCl ℓ) (End (PadicAlgCl ℓ) (P.extend ι).image)] :
    Continuous (adic F P j ℓ ι) := by
  have hr : Continuous (P.extend ι).rep := continuous_of_discreteTopology
  exact (scalar_continuous ℓ j).smul (hr.comp (InfiniteGalois.restrictNormalHom_continuous F))

end
end Level23.LineB.Tate
