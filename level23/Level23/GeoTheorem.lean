module
public import Level23.GeoInterface
public import Level23.GeoProduct

/-! The two simple geometric constituents of H⁰ of the cubic field.
The unconditional instantiation is in geometric121/GeometricFamily.lean. -/
@[expose] public section
open NumberField NumberField.InfinitePlace
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section
open Geom Reciprocity Adelic.Uniform ArtinMotive ArtinMotive.Geometry
open ArtinMotive.FullSymmetric
local notation "Qbar" => AlgebraicClosure ℚ
variable {m : Parameter} (h : System m)

structure GeometricReciprocity : Prop where
  scheme : IsCubicScheme m
  discriminant : NumberField.discr (F m) = disc m
  normal_closure : (NumberField.discr (L m)).natAbs = level m ^ 3
  signature : nrRealPlaces (F m) = 1 ∧ nrComplexPlaces (F m) = 1
  model : AutomorphicReciprocity h
  conductor : Adelic.Uniform.conductor h.datum = level m
  geometry : ∀ J : Inducing h.datum, ∀ W : Subobject m, W.toRepresentation.IsIrreducible →
    ∃ (P : Projector m) (M : Factors) (π : Packet m),
      Match W P M π ∧ (π = .trivial ∨ π = .plane h J) ∧
      ∀ Q : Projector m, realized m Q Qbar = pullback m W → Q = P
  cycles : ∀ J : Inducing h.datum, ∀ T : CyclePiece m, T.Simple →
    ∃ (P : Projector m) (M : Factors) (π : Packet m),
      Match T.part P M π ∧ (π = .trivial ∨ π = .plane h J) ∧
      (∀ ι : Qbar →+* ℂ, CycleRealization T M π ι) ∧
      (∃! c : LineB.Corner.Orbit (geometricAction (F m)) → Qbar,
        LineB.Corner.realize (geometricAction (F m)) c = T.p)
  occurrence : ∀ J : Inducing h.datum,
    (∃ P : Projector m, Match (cut (geometricAction (F m)) Qbar .constants)
      P lineM .trivial) ∧
    (∃ P : Projector m, Match (cut (geometricAction (F m)) Qbar .reduced)
      P (galoisFactors m) (.plane h J))
  dedekind : ∀ J : Inducing h.datum, DedekindProduct h J

theorem System.geometric : GeometricReciprocity h :=
  ⟨scheme m,field_discriminant m,splitting_discriminant m,signature m,
    h.automorphic,Adelic.Uniform.conductor_eq h.datum,every_summand h,primitive_match h,both h,h.dedekind_product⟩

end
end Level23.Artin.CubicFamily
