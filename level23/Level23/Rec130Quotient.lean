module
public import Level23.Rec130Cubic
public import Level23.Span128Theorem

/-! Any simple subquotient of the graded object over a cubic
splitting field. This includes mixed copies in the regular module. -/
@[expose] public section
open CategoryTheory Module Level23.Artin Level23.Reciprocity Level23.Cell
open scoped Classical
namespace Level23.LineB.Baez
noncomputable section
open CubicFamily CubicFamily.Split CubicFamily.Split.ArtinExtension Adelic.Uniform

local notation "Qbar" => AlgebraicClosure ℚ
variable {m : Parameter} {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

theorem subquotient (h : System m) (J : Inducing h.datum)
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k)
    (ρ : Representation k Gal(L m/ℚ) V) (r : ℕ)
    (M : Subrepresentation (graded (ρ.comp (Geom.restrict m)) ℓ r i))
    (N : Subrepresentation M.toRepresentation) (hs : N.quotient.IsIrreducible) :
    ∃! c : Fin (r+1) × Representation k Gal(L m/ℚ) (M.toSubmodule ⧸ N.toSubmodule),
      c.2.IsIrreducible ∧ N.quotient = Tate.twist c.2 (Geom.restrict m) (Tate.power ℓ c.1.val i) ∧
      ∃! d : Kind, Corresponds (c.2.comp (Geom.restrict m)) d
          (artinFactors m (d.slot Qbar)) (partner h J (d.slot Qbar)) ∧
        SignedLift (Density.weight c.2 c.1.val) c.1.val
          (artinFactors m (d.slot Qbar)) (partner h J (d.slot Qbar)) := by
  obtain ⟨c,⟨hc,he⟩,hu⟩ := Density.graded_classify _ (Geom.restrict_surjective m) ℓ i ρ r M N hs
  obtain ⟨hk,hi⟩ := quotient_action_simple c.2 hc
  obtain ⟨d,a,hd⟩ := ArtinExtension.reciprocity h J _ hk hi
  exact ⟨c,⟨hc,he,d,⟨a,lift_weight _ _ a hc⟩,fun b hb => hd b hb.1⟩,
    fun t ht => hu t ⟨ht.1,ht.2.1⟩⟩

end
end Level23.LineB.Baez
