import Mathlib

/-! Three adapters to preserve the signatures used in the exported proof.
All three are proved from the corresponding Mathlib 4.35.0 statements. -/

namespace ERHCompat
open MeasureTheory
open scoped ENNReal NNReal
universe u v
variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

theorem MeasureTheory.Measure.prod_apply_le [SFinite ν] {s : Set (α × β)} (hs : MeasurableSet s) :
    μ.prod ν s ≤ ∫⁻ x, ν (Prod.mk x ⁻¹' s) ∂μ :=
  _root_.MeasureTheory.Measure.prod_apply_le hs

theorem MeasureTheory.lintegral_prod_le [SFinite ν] (f : α × β → ℝ≥0∞) :
    ∫⁻ z, f z ∂μ.prod ν ≤ ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ :=
  _root_.MeasureTheory.lintegral_prod_le f

theorem WithZeroMulInt.toNNReal_neg_apply {e : ℝ≥0} (he : e ≠ 0)
    {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    WithZeroMulInt.toNNReal he x = e ^ Multiplicative.toAdd (WithZero.unzero hx) := by
  rw [WithZero.toAdd_unzero_eq_log hx, _root_.WithZeroMulInt.toNNReal_neg_apply he hx]

end ERHCompat
