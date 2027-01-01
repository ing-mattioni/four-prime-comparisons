module
public import Level23.GeoGeometry
public import Level23.GeoBridgeGeometry

/-! Compatibility of the general orbit-correspondence construction with
the automorphic theorem. The equality after extension is an equality
of subrepresentations of the original permutation representation. -/
@[expose] public section
open scoped Classical
open Level23.ArtinMotive
namespace Level23.LineB.Corner.Piece
noncomputable section
variable {G X k K : Type*} [Group G] [Field k] [Field K]
  [Fintype X] [DecidableEq X] {σ : G →* Equiv.Perm X}

theorem extend_op (P : Piece σ k) (ι : k →+* K) (f : X → k) :
    ι ∘ P.op f = (P.extend ι).op (ι ∘ f) := by
  change ι ∘ (Matrix.toLin' P.p f) = Matrix.toLin' (P.p.map ι) (ι ∘ f)
  ext i
  simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Matrix.map_apply]

theorem extend_part (P : Piece σ k) (ι : k →+* K) :
    changeCoeffs P.part ι = (P.extend ι).part := by
  apply Subrepresentation.toSubmodule_injective
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := x.property
    exact ⟨ι ∘ y,(P.extend_op ι y).symm.trans (congrArg (ι ∘ ·) hy)⟩
  · change LinearMap.range (Matrix.toLin' (P.p.map ι)) ≤ _
    rw [Matrix.range_toLin']
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hx : P.p.col j ∈ P.image := by
      change P.p.col j ∈ LinearMap.range (Matrix.toLin' P.p)
      rw [Matrix.range_toLin']
      exact Submodule.subset_span (Set.mem_range_self j)
    exact Submodule.subset_span ⟨⟨P.p.col j,hx⟩,rfl⟩

end
end Level23.LineB.Corner.Piece

namespace Level23.Artin.CubicFamily.Geom
noncomputable section
open ArtinMotive.Geometry Reciprocity Adelic.Uniform LineB.Corner
local notation "Qbar" => AlgebraicClosure ℚ
variable {m : Parameter} (h : System m)

abbrev CyclePiece (m : Parameter) := Piece (geometricAction (F m)) Qbar

def CycleRealization (T : CyclePiece m) (M : Factors) (π : Packet m) (ι : Qbar →+* ℂ) : Prop :=
  ∃! R : Representation ℂ Gal(L m/ℚ) (T.extend ι).image,
    (T.extend ι).rep = R.comp (restrict m) ∧
    ArithmeticData R M π.conductor π.parities.1 π.parities.2

theorem primitive_match (J : Inducing h.datum) (T : CyclePiece m) (hs : T.Simple) :
    ∃ (P : Projector m) (M : Factors) (π : Packet m),
      Match T.part P M π ∧ (π = .trivial ∨ π = .plane h J) ∧
      (∀ ι : Qbar →+* ℂ, CycleRealization T M π ι) ∧
      (∃! c : Orbit (geometricAction (F m)) → Qbar,
        LineB.Corner.realize (geometricAction (F m)) c = T.p) := by
  obtain ⟨P,M,π,a,b,_⟩ := every_summand h J T.part (T.irreducible.mpr hs)
  refine ⟨P,M,π,a,b,?_,full _ _ T.equivariant⟩
  intro ι
  let good (U : Subrepresentation (hZero ℂ (geometricAction (F m)))) : Prop :=
    ∃! R : Representation ℂ Gal(L m/ℚ) U.toSubmodule,
      U.toRepresentation = R.comp (restrict m) ∧
        ArithmeticData R M π.conductor π.parities.1 π.parities.2
  have ha : good (changeCoeffs T.part ι) := a.arithmetic ι
  rw [T.extend_part ι] at ha
  exact ha

end
end Level23.Artin.CubicFamily.Geom
