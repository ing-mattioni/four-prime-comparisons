import GeometricFamily
import Level23.UniqArtTrace
import Level23.UniqArtPermutation

/-! No assumption of the automorphy of the input representation. -/
open Level23.Artin Level23.ArtinMotive Level23.Adelic.Uniform
open scoped Classical ComplexConjugate
namespace Level23.Artin.CubicFamily
open Split Split.ArtinExtension
local notation "Qbar" => AlgebraicClosure ℚ

theorem universal123 (m : Parameter) {k V : Type} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (ρ : Representation k Absolute V)
    (hk : (Geom.restrict m).ker ≤ ρ.ker) (hs : ρ.IsIrreducible) :
    ∃! d : Kind, (∀ (j : Qbar →ₐ[ℚ] ℂ) (g : Absolute), (∀ x, j (g x) = conj (j x)) →
      LinearMap.trace k V (ρ g) = (d.value : k)) ∧
      Corresponds ρ d (artinFactors m (d.slot Qbar))
        (partner (family_system m) (reference (family_system m).datum) (d.slot Qbar)) :=
  reciprocity_by_trace (ρ := ρ) (family_system m) (reference (family_system m).datum) hk hs

theorem finite_set123 (m : Parameter) {X : Type} [Fintype X] [DecidableEq X]
    (σ : Absolute →* Equiv.Perm X) (W : Subrepresentation (hZero Qbar σ))
    (hk : (Geom.restrict m).ker ≤ σ.ker) (hs : W.toRepresentation.IsIrreducible) :
    ∃! d : Kind,
      PermutationMatch W d (artinFactors m (d.slot Qbar))
        (partner (family_system m) (reference (family_system m).datum) (d.slot Qbar)) ∧
      DescendedProjector W (artinFactors m (d.slot Qbar))
        (partner (family_system m) (reference (family_system m).datum) (d.slot Qbar)) :=
  finite_set W (family_system m) (reference (family_system m).datum) hk hs

end Level23.Artin.CubicFamily
