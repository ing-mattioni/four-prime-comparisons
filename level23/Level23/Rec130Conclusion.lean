module
public import Level23.Rec130Characters
public import Level23.Rec130Rigidity

/-! Conditional reciprocity by dense character comparison. The only index,
its Galois isomorphism class and the comparison of both L-functions follow
without an assumed filtration or an assumed equality of dimensions. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits Module Level23.Reciprocity
namespace Level23.LineB.Baez
noncomputable section
open Rank127
universe u

variable {k G V : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Group G]
    [TopologicalSpace G] [TopologicalSpace k] [T2Space k] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} {A : Catalogue} {r : ℕ} {w : ℤ} {B : Factors}

theorem identify (m : TraceMatch A ρ w B r) (hs : ρ.IsIrreducible) :
    r = 1 ∧ ∃! i, Nonempty (ρ.Equiv (m.action i)) ∧
      Answer A w (finrank k V) B (m.labels i) := by
  have hr := m.one hs
  subst r
  let := m.finite
  obtain ⟨_,⟨_,⟨⟨i,rfl⟩,ha⟩,_⟩⟩ := from_characters m hs
  refine ⟨rfl,i,⟨rigidity ρ (m.action i) ?_,ha⟩,fun _ _ => Subsingleton.elim _ _⟩
  intro g
  rw [m.character, Fintype.sum_unique, m.action_trace, Subsingleton.elim i default]

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

theorem simple_reciprocity (F : C ⥤ Rep.{u} k G) [F.Full] [F.Faithful]
    [F.PreservesZeroMorphisms] [F.essImage.IsClosedUnderSubobjects] (X : C) [Simple X]
    (m : TraceMatch A (F.obj X).ρ w B r) :
    r = 1 ∧ ∃! i, Nonempty ((F.obj X).ρ.Equiv (m.action i)) ∧
      Answer A w (finrank k (F.obj X)) B (m.labels i) :=
  identify m (Realization.irreducible F X)

end
end Level23.LineB.Baez
