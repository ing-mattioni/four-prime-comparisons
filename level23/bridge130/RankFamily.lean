import GeometricFamily
import Level23.Rank127Cubic

/-! No strong Artin input. In the cubic family the actual weight-zero
automorphic comparison instantiates the reduction for all Tate powers. -/
open Level23.Artin Level23.Adelic.Uniform Level23.LineB
open scoped Classical
namespace Level23.Artin.CubicFamily

local notation "Qbar" => AlgebraicClosure ℚ

theorem cubic_zero127 (m : Parameter) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (R : Representation ℂ Gal(L m/ℚ) V) (hs : R.IsIrreducible) :
    ∃ π : Split.Partner m, Rank127.WeightZero (Rank127.cubic m) R π :=
  Rank127.cubic_zero R (family_system m) (reference (family_system m).datum) hs

theorem cubic_tower127 (m : Parameter) {Y k : Type} [Field k] [NumberField k]
    [Fintype Y] [DecidableEq Y] {σ : Gal(L m/ℚ) →* Equiv.Perm Y}
    (P : Corner.Piece σ k) (u : k →+* ℂ) (hs : (P.extend u).Simple) :
    letI : Algebra (L m) Qbar := (Geom.embed m).toAlgebra
    ∃ (π : Split.Partner m) (a b : ℕ),
      Rank127.WeightZero (Rank127.cubic m) (P.extend u).rep π ∧
      Rank127.Tower (Rank127.cubic m) (L m) P u a b π :=
  by
    let _ : Algebra (L m) Qbar := (Geom.embed m).toAlgebra
    exact Rank127.cubic_power (family_system m) (reference (family_system m).datum) P u hs

end Level23.Artin.CubicFamily
