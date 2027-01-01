module
public import Level23.Rec130Blocks
public import Level23.Rec130Bounds
public import Level23.Rec130Gram

/-! No chosen filtration, rank equality or semisimplicity of the summands.
Even the rank equality follows from the trace comparison on a dense set. -/
@[expose] public section
open Level23.Reciprocity Module CategoryTheory
open scoped MonoidAlgebra
namespace Level23.LineB.Baez
noncomputable section
open Rank127

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} {A : Catalogue} {r : ℕ} {w : ℤ} {B : Factors}

theorem one_block [IsAlgClosed k] [FiniteDimensional k V]
    (hs : ρ.IsIrreducible) (d : Fin r → ℕ)
    (T : ∀ i, G → Matrix (Fin (d i)) (Fin (d i)) k)
    (hp : ∀ i, 0 < d i) (hd : ∑ i, d i = finrank k V)
    (h : ∀ g u : G, LinearMap.trace k V (ρ (g*u)) = ∑ i, (T i g * T i u).trace) :
    r = 1 := by
  have hn : Nontrivial ρ.asModule := IsSimpleModule.nontrivial k[G] _
  have hv : Nontrivial V := ρ.asModuleEquiv.injective.nontrivial
  exact length_one d finrank_pos hp hd (gram_bound ρ d T (burnside ρ) (trace_test ρ) h)

variable [TopologicalSpace G] [TopologicalSpace k] [T2Space k] [CharZero k] [IsAlgClosed k]

theorem TraceMatch.one (m : TraceMatch A ρ w B r) (hs : ρ.IsIrreducible) : r = 1 := by
  let := m.finite
  apply one_block hs (fun i => A.rank (m.labels i)) (fun i => m.pieces i)
    m.positive m.dimension
  intro g u
  simpa only [map_mul] using m.character (g*u)

theorem from_characters (m : TraceMatch A ρ w B r) (hs : ρ.IsIrreducible) :
    r = 1 ∧ ∃! π, π ∈ Set.range m.labels ∧ Answer A w (finrank k V) B π := by
  have hr := m.one hs
  subst r
  let t : Match A ρ w B 1 := ⟨m.finite, singleFiltration ρ, m.labels, m.cusp,
    m.dimension, m.motive, m.standard, m.trace, m.infinity⟩
  exact extract t hs

def TraceMatch.action (m : TraceMatch A ρ w B r) (i : Fin r) :
    Representation k G (Fin (A.rank (m.labels i)) → k) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (m.pieces i)

omit [T2Space k] [CharZero k] [IsAlgClosed k] in
theorem TraceMatch.action_trace (m : TraceMatch A ρ w B r) (i : Fin r) (g : G) :
    LinearMap.trace k _ (m.action i g) = (m.pieces i g).trace :=
  Matrix.trace_toLin'_eq _

end
end Level23.LineB.Baez
