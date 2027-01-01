module
public import Mathlib.NumberTheory.Modular
public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section
open scoped MatrixGroups
namespace Level23.Adelic

scoped instance slMeas : MeasurableSpace SL(2,ℝ) := borel _
scoped instance slBorel : BorelSpace SL(2,ℝ) := ⟨rfl⟩
scoped instance slCompact : LocallyCompactSpace SL(2,ℝ) :=
  by
    let _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
      inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
    exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

end Level23.Adelic
