module
public import Level23.GeoBridgeCoefficients
public import Level23.HZeroScheme

/-! Geometric application to the points of Spec F over the algebraic
closure of ℚ, for every number field F. No assumption on the Galois
group, its degree, multiplicities or primitivity of its action. -/
@[expose] public section
open Level23.ArtinMotive Level23.ArtinMotive.Geometry
open scoped Classical
namespace Level23.LineB.Corner
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ

variable (F : Type) [Field F] [NumberField F]
  {K : Type*} [Field K]

theorem continuous_realization (P : Piece (geometricAction F) K)
    [TopologicalSpace (Module.End K P.image)] : Continuous P.rep := by
  let s := Function.surjInv (pointsAction F).rangeRestrict_surjective
  let φ : Equiv.Perm (Points F) → Module.End K P.image := fun τ =>
    if h : τ ∈ (pointsAction F).range then P.rep (s ⟨τ,h⟩) else 0
  have he : P.rep = φ ∘ pointsAction F := by
    funext g
    rw [Function.comp_apply, show φ (pointsAction F g) =
      P.rep (s ((pointsAction F).rangeRestrict g)) from dite_eq_left (show pointsAction F g ∈ (pointsAction F).range from ⟨g,rfl⟩)]
    have hh := congrArg Subtype.val
      (Function.surjInv_eq (pointsAction F).rangeRestrict_surjective
        ((pointsAction F).rangeRestrict g))
    change pointsAction F (s ((pointsAction F).rangeRestrict g)) = pointsAction F g at hh
    have hg : geometricAction F (s ((pointsAction F).rangeRestrict g)) = geometricAction F g :=
      congrArg (pointsEquiv F).permCongr hh
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext i
    change x.val (geometricAction F g⁻¹ i) =
      x.val (geometricAction F (s ((pointsAction F).rangeRestrict g))⁻¹ i)
    rw [map_inv,map_inv,hg]
  rw [he]
  let _ : TopologicalSpace (Equiv.Perm (Points F)) := ⊥
  let _ : DiscreteTopology (Equiv.Perm (Points F)) := ⟨rfl⟩
  exact (continuous_of_discreteTopology : Continuous φ).comp (pointsAction_continuous F)

def Realization (P : Piece (geometricAction F) K) (n : ℕ) : Prop :=
  SimplePart (hZero K (geometricAction F)) P.image ∧ P.rep.IsIrreducible ∧
  Module.finrank K P.image = n ∧ (Set.range P.rep).Finite ∧
  ∀ _ : TopologicalSpace (Module.End K P.image), Continuous P.rep

theorem realization_all (E : IntermediateField ℚ Qbar) (P : Piece (geometricAction F) E)
    (h : (P.extend (algebraMap E Qbar)).Simple) [CharZero K] (i : E →+* K) :
    Realization F (P.extend i) (Module.finrank E P.image) :=
  ⟨(P.extend i).part_iff.mpr (P.absolute E h i),
    (P.extend i).irreducible.mpr (P.absolute E h i),
    P.rank_extend i,(P.extend i).finite,fun _ => continuous_realization _ _⟩

/-- All embeddings in ℂ and in algebraic closures of ℚℓ can be chosen
after choosing the same number field and orbit-cycle correspondence. -/
theorem geometric_degree_zero
    (W : Subrepresentation (hZero Qbar (geometricAction F)))
    (hs : W.toRepresentation.IsIrreducible) :
    ∃ (E : IntermediateField ℚ Qbar) (_ : NumberField E) (P : Piece (geometricAction F) E),
      (P.extend (algebraMap E Qbar)).part = W ∧
      (∃! c : Orbit (geometricAction F) → E, realize (geometricAction F) c = P.p) ∧
      P.Simple ∧
      (∀ i : E →+* ℂ, Realization F (P.extend i) (Module.finrank Qbar W.toSubmodule)) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        Nonempty (E →+* AlgebraicClosure ℚ_[ℓ]) ∧
        ∀ i : E →+* AlgebraicClosure ℚ_[ℓ],
          Realization F (P.extend i) (Module.finrank Qbar W.toSubmodule) := by
  obtain ⟨Q,hQ,hq⟩ := primitive_realization W hs
  obtain ⟨E,hE,P,rfl⟩ := Q.over_number_field
  have he : Module.finrank Qbar W.toSubmodule = Module.finrank E P.image := by
    rw [← hQ]
    exact P.rank_extend _
  rw [he]
  refine ⟨E,hE,P,hQ,full _ P.p P.equivariant,?_,realization_all _ E P hq,?_⟩
  · have hh := P.absolute E hq (RingHom.id E)
    have h : P.extend (RingHom.id E) = P := Piece.ext rfl
    rwa [h] at hh
  intro ℓ _
  exact ⟨⟨(IsAlgClosed.lift : E →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ]).toRingHom⟩,
    realization_all _ E P hq⟩

end
end Level23.LineB.Corner
