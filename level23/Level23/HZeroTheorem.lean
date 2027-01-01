module
public import Level23.HZeroSchemeImages
public import Level23.HZeroZeta

/-!
Reciprocity on the smooth projective zero-dimensional scheme cut out
by X³ − X − 1. Here H⁰ means functions on geometric points, with the
geometric Galois action. No assertion about higher cohomology is used.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry
namespace Level23.ArtinMotive.Geometry
noncomputable section
open CubicField Reciprocity
local notation "Qbar" => AlgebraicClosure ℚ

/-- A fixed pair of arithmetic and automorphic data works for every
embedding of the algebraic coefficients in ℂ. -/
theorem geometric_reciprocity
    (W : Subrepresentation (hZero Qbar (geometricAction F)))
    (hs : W.toRepresentation.IsIrreducible) :
    ∃ (P : CubicProjector Qbar) (M : Factors) (π : Model),
      P.image = pulled W ∧ (∀ Q, Q.image = pulled W → Q = P) ∧
      Nonempty (W.toRepresentation.Equiv P.rep) ∧
      Module.finrank Qbar W.toSubmodule = π.degree ∧
      π.CuspidalUnitary ∧
      (∀ ι : Qbar →+* ℂ, Corresponds P ι M π) ∧
      ∃ (hm : M.Valid) (hp : π.factors.Valid),
        M.ordinary hm = π.factors.ordinary hp ∧ M.completed hm = π.factors.completed hp := by
  let ι := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom
  have e := pulled_equiv W
  obtain ⟨P,M,π,hP,hu,hι,h⟩ := cubic_h0_all ι (pulled W) ((CubicProjector.equiv_simple e).mp hs)
  rw [← hP] at e
  exact ⟨P,M,π,hP,hu,⟨e⟩,e.toLinearEquiv.finrank_eq.trans hι.rank,hι.automorphic,h,
    hι.motiveValid,hι.modelValid,hι.ordinary,hι.completed⟩

/-- The projective model and the complete degree-zero statement,
including both identities for the actual ranks one and two. -/
theorem level23_h0 :
    Etale (structureMap F) ∧ SmoothOfRelativeDimension 0 (structureMap F) ∧
    IsProper (structureMap F) ∧
    (∃ i : Spec (CommRingCat.of F) ⟶ projectiveLine,
      IsClosedImmersion i ∧ i ≫ projection = structureMap F) ∧
    Fintype.card (GeometricPoint F) = 3 ∧
    ∀ W : Subrepresentation (hZero Qbar (geometricAction F)),
      W.toRepresentation.IsIrreducible →
      ∃ (P : CubicProjector Qbar) (M : Factors) (π : Model),
        P.image = pulled W ∧ Nonempty (W.toRepresentation.Equiv P.rep) ∧
        Module.finrank Qbar W.toSubmodule = π.degree ∧
        (π.degree = 1 ∨ π.degree = 2) ∧ π.CuspidalUnitary ∧
        (∀ ι : Qbar →+* ℂ, Corresponds P ι M π) ∧
        ∃ (hm : M.Valid) (hp : π.factors.Valid),
          M.ordinary hm = π.factors.ordinary hp ∧ M.completed hm = π.factors.completed hp := by
  refine ⟨etale F,smooth_zero F,proper F,projective,cubic_geometric_card,?_⟩
  intro W hs
  obtain ⟨P,M,π,hP,_,e,hr,hπ,hc,he⟩ := geometric_reciprocity W hs
  exact ⟨P,M,π,hP,e,hr,hr ▸ geometric_rank W hs,hπ,hc,he⟩

/-- Both alternatives occur over the algebraic numbers. -/
theorem both_ranks :
    (∃ P : CubicProjector Qbar, P.rep.IsIrreducible ∧
      ∀ ι : Qbar →+* ℂ, Corresponds P ι lineM (.character 1)) ∧
    (∀ (A : Models) (T : Family) (σ : Adelic.Place → Bool), ∃ P : CubicProjector Qbar,
      P.rep.IsIrreducible ∧ ∀ ι : Qbar →+* ℂ, Corresponds P ι (planeM A) (.petersson23 T σ)) := by
  exact ⟨⟨CubicProjector.line Qbar,CubicProjector.line_simple Qbar,
    fun ι => cubic_constants _ ι rfl⟩,fun A T σ =>
    ⟨CubicProjector.plane Qbar,CubicProjector.plane_simple Qbar,
      fun ι => cubic_trace_kernel _ ι rfl A T σ⟩⟩

end
end Level23.ArtinMotive.Geometry
