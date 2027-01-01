import RankFamily
import Level23.Rec130Quotient

/-! Specialization to every positive odd parameter with no residual
class field theory or general automorphy hypothesis. -/
open Level23.Artin Level23.Adelic.Uniform Level23.LineB Level23.Cell CategoryTheory
open scoped Classical
namespace Level23.Artin.CubicFamily
open Baez Split Split.ArtinExtension
local notation "Qbar" => AlgebraicClosure ℚ

theorem signed130 (m : Parameter) {k : Type} [Field k] [CharZero k]
    (X : CategoryAt m k) [Simple X] :
    ∃! j : ℤ, ∃ ρ : Representation k Gal(L m/ℚ) X.obj,
      ρ.IsIrreducible ∧ X.obj.ρ = Density.weight ρ j ∧
      ∃! d : Kind, Corresponds (ρ.comp (Geom.restrict m)) d
          (artinFactors m (d.slot Qbar))
          (partner (family_system m) (reference (family_system m).datum) (d.slot Qbar)) ∧
        SignedLift X.obj.ρ j (artinFactors m (d.slot Qbar))
          (partner (family_system m) (reference (family_system m).datum) (d.slot Qbar)) :=
  signed_cubic (family_system m) (reference (family_system m).datum) X

theorem subquotient130 (m : Parameter) {k V : Type} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k)
    (ρ : Representation k Gal(L m/ℚ) V) (r : ℕ)
    (M : Subrepresentation (graded (ρ.comp (Geom.restrict m)) ℓ r i))
    (N : Subrepresentation M.toRepresentation) (hs : N.quotient.IsIrreducible) :
    ∃! c : Fin (r+1) × Representation k Gal(L m/ℚ) (M.toSubmodule ⧸ N.toSubmodule),
      c.2.IsIrreducible ∧ N.quotient = Tate.twist c.2 (Geom.restrict m) (Tate.power ℓ c.1.val i) ∧
      ∃! d : Kind, Corresponds (c.2.comp (Geom.restrict m)) d
          (artinFactors m (d.slot Qbar))
          (partner (family_system m) (reference (family_system m).datum) (d.slot Qbar)) ∧
        SignedLift (Density.weight c.2 c.1.val) c.1.val
          (artinFactors m (d.slot Qbar))
          (partner (family_system m) (reference (family_system m).datum) (d.slot Qbar)) :=
  Baez.subquotient (family_system m) (reference (family_system m).datum) ℓ i ρ r M N hs

end Level23.Artin.CubicFamily
