module
public import Level23.UniqArtRegular

/-! Classification up to isomorphism over every characteristic-zero
field, using projections rather than an algebraic closure. Each class
has a single chosen rational orbit projector. -/
@[expose] public section
open scoped Classical TensorProduct
namespace Level23.Artin.CubicFamily.Split.ArtinExtension
noncomputable section
open ArtinMotive Representation

inductive Kind
  | unit | sign | plane
deriving DecidableEq

def Kind.slot (k : Type) : Kind → Shape k
  | .unit => .constants
  | .sign => .alternating
  | .plane => .plane none

variable {m : Parameter} {k K V : Type} [Field k] [CharZero k] [Field K] [CharZero K]
    [AddCommGroup V] [Module k V] (ρ : Representation k Absolute V)

omit [CharZero k] [CharZero K] in
theorem Kind.natural (ι : k →+* K) (d : Kind) : (d.slot k).extend ι = d.slot K := by
  cases d <;> rfl

def Kind.rational (d : Kind) (m : Parameter) : Cycle m ℚ := preferred m (d.slot ℚ)

theorem Kind.realized (d : Kind) :
    ((d.rational m).extend (algebraMap ℚ k)).part = locus m (d.slot k) := by
  rw [Kind.rational,preferred_extend,Kind.natural,preferred_part]

theorem Kind.unique {d e : Kind}
    (i : (locus m (d.slot k)).toRepresentation.Equiv (locus m (e.slot k)).toRepresentation) :
    d = e := by
  have he := i.toLinearEquiv.finrank_eq
  rw [locus_rank,locus_rank] at he
  cases d <;> cases e <;> simp [Kind.slot,Shape.degree] at he ⊢
  · exact (line_distinct m k).false
      (((constantEquiv m k).symm.trans i).trans (alternatingEquiv m k))
  · exact (line_distinct m k).false
      (((constantEquiv m k).symm.trans i.symm).trans (alternatingEquiv m k))

theorem classify (h : (Geom.restrict m).ker ≤ ρ.ker) (hs : ρ.IsIrreducible) :
    ∃! d : Kind, Nonempty (ρ.Equiv (locus m (d.slot k)).toRepresentation) := by
  obtain ⟨U,⟨e⟩⟩ := in_regular ρ h hs
  have he : ∃ d : Kind, Nonempty (ρ.Equiv (locus m (d.slot k)).toRepresentation) := by
    rcases Proj.either U ((CubicProjector.equiv_simple e).mp hs) with hu|hs'|hl|hr
    · exact ⟨.unit,⟨(e.trans ((Proj.one U).ofBijective hu)).trans (constantEquiv m k).symm⟩⟩
    · exact ⟨.sign,⟨(e.trans ((Proj.sign U).ofBijective hs')).trans (alternatingEquiv m k).symm⟩⟩
    · exact ⟨.plane,⟨(e.trans ((Proj.left U).ofBijective hl)).trans (graphEquiv m none).symm⟩⟩
    · exact ⟨.plane,⟨(e.trans ((Proj.right U).ofBijective hr)).trans (graphEquiv m none).symm⟩⟩
  obtain ⟨d,⟨f⟩⟩ := he
  exact ⟨d,⟨f⟩,fun _ ⟨g⟩ => Kind.unique (g.symm.trans f)⟩

theorem scalar_model {d : Kind} (e : ρ.Equiv (locus m (d.slot k)).toRepresentation)
    (ι : k →+* K) :
    letI := ι.toAlgebra
    Nonempty ((extend K ρ).Equiv (locus m (d.slot K)).toRepresentation) := by
  let _ := ι.toAlgebra
  have f := (extendEquiv K e).trans (scalarEquiv K (locus m (d.slot k)))
  rw [change_locus,Kind.natural] at f
  exact ⟨f⟩

theorem rational_classification (h : (Geom.restrict m).ker ≤ ρ.ker) (hs : ρ.IsIrreducible) :
    ∃! d : Kind, (d.rational m).Simple ∧
      Nonempty (ρ.Equiv ((d.rational m).extend (algebraMap ℚ k)).rep) ∧
      ∀ (F : Type) [Field F] [CharZero F] (ι : k →+* F),
        letI := ι.toAlgebra
        Nonempty ((extend F ρ).Equiv ((d.rational m).extend (algebraMap ℚ F)).rep) ∧
        (extend F ρ).IsIrreducible := by
  obtain ⟨d,⟨e⟩,hu⟩ := classify ρ h hs
  refine ⟨d,⟨preferred_simple m _,?_,?_⟩,?_⟩
  · rw [LineB.Corner.Piece.rep,Kind.realized]
    exact ⟨e⟩
  · intro F _ _ ι
    let _ := ι.toAlgebra
    obtain ⟨f⟩ := scalar_model ρ e ι
    rw [LineB.Corner.Piece.rep,Kind.realized]
    exact ⟨⟨f⟩,(CubicProjector.equiv_simple f).mpr (locus_simple m _)⟩
  intro t ht
  apply hu
  have a := ht.2.1
  rw [LineB.Corner.Piece.rep,Kind.realized] at a
  exact a

end
end Level23.Artin.CubicFamily.Split.ArtinExtension
