module
public import Mathlib

/-! Cardinality of a coefficient field for a geometric realization.
The upper bound uses the rational Cauchy sequence model of ℚₗ, and
the lower bound follows from metric completeness of the base field. -/
@[expose] public section
open Cardinal
namespace Level23.LineB

theorem mk_padic (ℓ : ℕ) [Fact ℓ.Prime] : Cardinal.mk ℚ_[ℓ] = Cardinal.continuum := by
  refine le_antisymm ?_ (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[ℓ])
  calc
    Cardinal.mk ℚ_[ℓ] ≤ Cardinal.mk (PadicSeq ℓ) :=
      Cardinal.mk_quotient_le (s := CauSeq.equiv)
    _ ≤ Cardinal.mk (ℕ → ℚ) := Cardinal.mk_subtype_le (IsCauSeq (padicNorm ℓ))
    _ = Cardinal.continuum := by
      rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_nat,
        Cardinal.mk_eq_aleph0 ℚ,Cardinal.aleph0_power_aleph0]

theorem mk_padicAlgCl (ℓ : ℕ) [Fact ℓ.Prime] :
    Cardinal.mk (PadicAlgCl ℓ) = Cardinal.continuum := by
  apply le_antisymm
  · refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] (PadicAlgCl ℓ)).trans ?_
    rw [mk_padic, max_eq_left Cardinal.aleph0_lt_continuum.le]
  · rw [← mk_padic ℓ]
    exact Cardinal.mk_le_of_injective (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective

end Level23.LineB
