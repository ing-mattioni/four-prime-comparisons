import AutomorphicFamily
import Level23.GeoTheorem

/-! No assumption of existence of an automorphic system, of local comparison,
or of continuation is present in any of these statements. -/
open NumberField NumberField.Units
open Level23.Adelic.Uniform Level23.Reciprocity
open scoped Classical
namespace Level23.Artin.CubicFamily
open Geom
local notation "Qbar" => AlgebraicClosure ℚ

theorem geometric121 (m : Parameter) : GeometricReciprocity (family_system m) :=
  (family_system m).geometric

theorem family_h0_reciprocity (m : Parameter) (W : Subobject m)
    (hs : W.toRepresentation.IsIrreducible) :
    ∃ (P : Projector m) (M : Factors) (π : Packet m),
      Match W P M π ∧ (∀ ι : Qbar →+* ℂ, Realization W M π ι) ∧ π.CuspidalUnitary ∧
      Module.finrank Qbar W.toSubmodule = π.degree ∧
      (∃ h : M.Valid, M.ordinary h = π.Lfun ∧ M.completed h = π.completed) ∧
      ∀ Q : Projector m, realized m Q Qbar = pullback m W → Q = P := by
  obtain ⟨P,M,π,a,_,hu⟩ :=
    (geometric121 m).geometry (reference (family_system m).datum) W hs
  exact ⟨P,M,π,a,a.arithmetic,a.automorphic,a.rank,⟨a.valid,a.ordinary _,a.completed _⟩,hu⟩

theorem family_cycles (m : Parameter) (T : CyclePiece m) (hs : T.Simple) :
    ∃ (P : Projector m) (M : Factors) (π : Packet m), Match T.part P M π ∧
      ∀ ι : Qbar →+* ℂ, CycleRealization T M π ι := by
  obtain ⟨P,M,π,a,_,hu,_⟩ :=
    (geometric121 m).cycles (reference (family_system m).datum) T hs
  exact ⟨P,M,π,a,hu⟩

theorem family_dedekind (m : Parameter) (J : Inducing (family_system m).datum) :
    DedekindProduct (family_system m) J := (geometric121 m).dedekind J

theorem family_value_one (m : Parameter) :
    ∃ π : Packet m, π.CuspidalUnitary ∧ π.degree = 2 ∧ π.conductor = level m ∧
      (∀ s : ℂ, 1 < s.re → dedekindZeta (F m) s = riemannZeta s * π.Lfun s) ∧
      π.Lfun 1 = ((2 * Real.pi * regulator (F m) * classNumber (F m) /
        Real.sqrt (level m) : ℝ) : ℂ) ∧ 0 < (π.Lfun 1).re := by
  let J := reference (family_system m).datum
  have a := family_dedekind m J
  exact ⟨.plane (family_system m) J,Packet.unitary _,rfl,(geometric121 m).conductor,
    a.ordinary,a.class_number,a.positive⟩

end Level23.Artin.CubicFamily
