import UniversalFamily
import Level23.CellUniform

/-! Simultaneous arithmetic and analytic comparison over every algebraic
coefficient field of characteristic zero and for every nonnegative twist. -/
open Level23.Artin Level23.Adelic.Uniform Level23.Cell
open scoped Classical
namespace Level23.Artin.CubicFamily
open Split Split.ArtinExtension
local notation "Qbar" => AlgebraicClosure ℚ

theorem tate124 (m : Parameter) {k V : Type} [Field k] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] [AddCommGroup V] [Module k V] (ρ : Representation k Absolute V)
    (hk : (Geom.restrict m).ker ≤ ρ.ker) (hs : ρ.IsIrreducible) :
    ∃! d : Kind, Tower ρ d (artinFactors m (d.slot Qbar))
        (partner (family_system m) (reference (family_system m).datum) (d.slot Qbar)) := by
  obtain ⟨d,a,hu⟩ := ArtinExtension.reciprocity (family_system m)
    (reference (family_system m).datum) ρ hk hs
  exact ⟨d,tower ρ a,fun t ht => hu t ht.all.artin⟩

end Level23.Artin.CubicFamily
