module
public import Level23.Rec130Realization
public import Level23.Rec130Signed
public import Level23.Simple129Regular
public import Level23.Rank127Cubic

/-! A concrete, signed reciprocity theorem. The source is the full
subcategory of representations regular in the coordinates of the finite
cubic quotient times Gₘ. No external automorphy hypothesis or abstract
isobaric matching datum is needed after supplying the verified cubic family. -/
@[expose] public section
open CategoryTheory Module Level23.Artin Level23.Reciprocity Level23.Cell
open scoped Classical MonoidAlgebra
namespace Level23.LineB.Baez
noncomputable section
open CubicFamily CubicFamily.Split CubicFamily.Split.ArtinExtension Adelic.Uniform

local notation "Qbar" => AlgebraicClosure ℚ
variable {m : Parameter} {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

abbrev CategoryAt (m : Parameter) (k : Type) [Field k] :=
  (Realization.polynomialRep.{0} (Density.coordinates (Γ := Gal(L m/ℚ)) (k := k))).FullSubcategory

structure SignedLift (R : Representation k (Gal(L m/ℚ) × kˣ) V) (j : ℤ)
    (D : Factors) (π : Partner m) : Prop where
  finite : FiniteDimensional k V
  global : Answer (Rank127.cubic m) (2*j) (finrank k V) (shift (2*j) D) π
  local_comparison : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k),
    letI := finite
    Representation.IsIrreducible (R.comp (Density.joint (Geom.restrict m) ℓ i)) ∧
    ∀ σ : k →+* ℂ, LocalMatch (R.comp (Density.joint (Geom.restrict m) ℓ i)) σ ℓ
      (shift (2*j) D)

omit [CharZero k] in
theorem quotient_action_simple (R : Representation k Gal(L m/ℚ) V)
    (hs : R.IsIrreducible) :
    (Geom.restrict m).ker ≤ (R.comp (Geom.restrict m)).ker ∧
    Representation.IsIrreducible (R.comp (Geom.restrict m)) := by
  constructor
  · intro g hg
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hg,map_one]
  have eq : Tate.twist R (Geom.restrict m) 1 = R.comp (Geom.restrict m) := by
    apply MonoidHom.ext
    intro g
    change (1 : k) • R (Geom.restrict m g) = R (Geom.restrict m g)
    rw [one_smul]
  rw [← eq]
  exact (Tate.twist_irreducible_iff _ _ _ (Geom.restrict_surjective m)).mpr hs

theorem lift_weight {d : Kind} {D : Factors} {π : Partner m} (j : ℤ)
    (ρ : Representation k Gal(L m/ℚ) V)
    (a : Corresponds (ρ.comp (Geom.restrict m)) d D π)
    (hs : ρ.IsIrreducible) :
    SignedLift (Density.weight ρ j) j D π := by
  have he : D = π.factors := by
    exact congrArg₂ Factors.mk (funext a.comparison.finite) (funext a.comparison.infinity)
  have he' : shift (2*j) D = shift (2*j) ((Rank127.cubic m).data π) :=
    congrArg (shift (2*j)) he
  refine ⟨a.finite,⟨a.automorphic,a.rank.symm,he',analytic _ he'⟩,?_⟩
  intro ℓ _ i
  rw [restrict_weight]
  refine ⟨(Tate.twist_irreducible_iff (ρ.comp (Geom.restrict m)) (MonoidHom.id Absolute) (multiplier ℓ i j) Function.surjective_id).mpr ?_,signed_local ℓ i j a⟩
  exact (quotient_action_simple ρ hs).2

theorem signed_cubic (h : System m) (J : Inducing h.datum)
    (X : CategoryAt m k) [Simple X] :
    ∃! j : ℤ, ∃ ρ : Representation k Gal(L m/ℚ) X.obj,
      ρ.IsIrreducible ∧ X.obj.ρ = Density.weight ρ j ∧
      ∃! d : Kind, Corresponds (ρ.comp (Geom.restrict m)) d
          (artinFactors m (d.slot Qbar)) (partner h J (d.slot Qbar)) ∧
        SignedLift X.obj.ρ j (artinFactors m (d.slot Qbar)) (partner h J (d.slot Qbar)) := by
  have hd := Density.dense_of_surjective (q := MonoidHom.id (Gal(L m/ℚ) × kˣ))
    Function.surjective_id Density.coordinates
  have hs : X.obj.ρ.IsIrreducible :=
    (Realization.regular_simple _ _ hd X).mp inferInstance
  have hn : Nontrivial X.obj.ρ.asModule :=
    IsSimpleModule.nontrivial k[Gal(L m/ℚ) × kˣ] _
  have : Nontrivial X.obj := X.obj.ρ.asModuleEquiv.injective.nontrivial
  have hr : Density.Regular Density.coordinates X.obj.ρ := X.property
  obtain ⟨j,⟨ρ,hρ,he⟩,hu⟩ := Density.classify hr hs
  obtain ⟨hk,hi⟩ := quotient_action_simple ρ hρ
  obtain ⟨d,a,hd'⟩ := ArtinExtension.reciprocity h J _ hk hi
  refine ⟨j,⟨ρ,hρ,he,d,⟨a,?_⟩,fun b hb => hd' b hb.1⟩,?_⟩
  · rw [he]
    exact lift_weight j ρ a hρ
  · rintro r ⟨τ,hτ,et,_⟩
    exact hu r ⟨τ,hτ,et⟩

end
end Level23.LineB.Baez
