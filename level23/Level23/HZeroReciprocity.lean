module
public import Level23.HZeroModels
public import Level23.HZeroAlgebraImages

/-!
For every simple constituent of H⁰ of the cubic finite étale algebra,
give its actual finite-quotient realization, an irreducible unitary
cuspidal model of the same degree, and both meromorphic identities.
The coefficient field and its complex embedding are arbitrary.
-/
@[expose] public section
open NumberField
namespace Level23.ArtinMotive
noncomputable section
open Reciprocity Adelic Adelic.Principal
variable {k : Type*} [Field k] [CharZero k]

/-- At weight zero both identities have zero shift. The ordinary and
completed functions on the two sides are obtained independently by
normalizing meromorphic continuations of their respective local data. -/
structure Corresponds (P : CubicProjector k) (ι : k →+* ℂ)
    (M : Factors) (π : Model) : Prop where
  arithmetic : Realizes (P.extend ι).rep M
  simple : (P.extend ι).rep.IsIrreducible
  rank : Module.finrank k (LinearMap.range P.op) = π.degree
  automorphic : π.CuspidalUnitary
  finite : ∀ p, M.poly p = π.factors.poly p
  arch : ∀ s, M.scale s = π.factors.scale s
  motiveValid : M.Valid
  modelValid : π.factors.Valid
  ordinary : M.ordinary motiveValid = π.factors.ordinary modelValid
  completed : M.completed motiveValid = π.factors.completed modelValid

theorem cubic_constants (P : CubicProjector k) (ι : k →+* ℂ)
    (h : P.op = 1 - projector k (Points CubicField.F)) :
    Corresponds P ι lineM (.character 1) := by
  have ha : lineM.Valid := ⟨_,_,line_continues⟩
  have hb : (oneFactors 1).Valid := ⟨_,_,one_continues⟩
  have eq := lineM.compare ha hb (fun p => (one_poly p).symm) line_scale
  exact ⟨.descend lineR ((P.extend ι).line_equiv (P.extend_line ι h)) line_data,
    P.extend_simple ι (P.simple_iff.mpr (.inl h)),P.line_rank h,Model.constants,
    fun p => (one_poly p).symm,line_scale,ha,hb,eq.1,eq.2⟩

/-- Arbitrary arithmetic coordinates and choices of the two inducing
characters. This includes the reversed order at the ramified prime. -/
theorem cubic_trace_kernel (P : CubicProjector k) (ι : k →+* ℂ)
    (h : P.op = projector k (Points CubicField.F))
    (A : Models) (F : Family) (σ : Place → Bool) :
    Corresponds P ι (planeM A) (.petersson23 F σ) := by
  let T := ((P.extend ι).plane_equiv (P.extend_plane ι h)).trans cubic_equivalence
  exact ⟨.descend Artin.rho T (plane_data A),P.extend_simple ι (P.simple_iff.mpr (.inr h)),
    P.plane_rank h,two_automorphic F σ,fun p => (two_poly F σ A p).symm,
    fun s => (two_scale F σ A s).symm,⟨_,_,plane_continues A⟩,⟨_,_,two_continues F σ⟩,
    (plane_equality F σ A).1,(plane_equality F σ A).2⟩

/-- Reciprocity for every simple equivariant projector, simultaneously
for all complex embeddings of the coefficient field. -/
theorem cubic_h0_reciprocity (P : CubicProjector k) (ι : k →+* ℂ) (h : P.rep.IsIrreducible) :
    ∃ (M : Factors) (π : Model), Corresponds P ι M π ∧
      ∀ j : k →+* ℂ, Corresponds P j M π := by
  rcases P.simple_iff.mp h with e|e
  · exact ⟨lineM,.character 1,cubic_constants P ι e,fun j => cubic_constants P j e⟩
  obtain ⟨A,_⟩ := Artin.models_exist
  exact ⟨planeM A,.petersson23 parameter (fun _ => false),
    cubic_trace_kernel P ι e A parameter (fun _ => false),
    fun j => cubic_trace_kernel P j e A parameter (fun _ => false)⟩

/-- No splitting hypothesis on the subrepresentation. The coefficient
field is now the algebraic closure, and an embedding is supplied. -/
theorem cubic_h0_all (ι : AlgebraicClosure ℚ →+* ℂ)
    (W : Subrepresentation (hZero (AlgebraicClosure ℚ) (pointsAction CubicField.F)))
    (hs : W.toRepresentation.IsIrreducible) :
    ∃ (P : CubicProjector (AlgebraicClosure ℚ)) (M : Factors) (π : Model),
      P.image = W ∧ (∀ Q, Q.image = W → Q = P) ∧ Corresponds P ι M π ∧
      (∀ j : AlgebraicClosure ℚ →+* ℂ, Corresponds P j M π) := by
  obtain ⟨P,hP,hu⟩ := CubicProjector.unique_projector W
  subst W
  obtain ⟨M,π,hι,h⟩ := cubic_h0_reciprocity P ι hs
  exact ⟨P,M,π,rfl,hu,hι,h⟩

theorem cubic_h0_algebraic
    (W : Subrepresentation (hZero (AlgebraicClosure ℚ) (pointsAction CubicField.F)))
    (hs : W.toRepresentation.IsIrreducible) :
    ∃ (P : CubicProjector (AlgebraicClosure ℚ)) (M : Factors) (π : Model)
      (ι : AlgebraicClosure ℚ →+* ℂ), P.image = W ∧ Corresponds P ι M π := by
  let ι := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨P,M,π,hP,_,h,_⟩ := cubic_h0_all ι W hs
  exact ⟨P,M,π,ι,hP,h⟩

end
end Level23.ArtinMotive
