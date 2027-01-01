module
public import Level23.Rec130Realization
public import Level23.Rec130Burnside

/-! A trace comparison with actual group representations, without a filtration.
A topologically dense test set suffices, provided both characters are continuous.
The test representations are not assumed semisimple. -/
@[expose] public section
open Level23.Reciprocity Module
open scoped MonoidAlgebra
namespace Level23.LineB.Baez
noncomputable section
open Rank127

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} {A : Catalogue} {r : ℕ} {w : ℤ} {B : Factors}

def singleFiltration (ρ : Representation k G V) [ρ.IsIrreducible] : Filtration ρ 1 where
  step i := if i.val = 0 then ⊥ else ⊤
  strict := by
    let : IsSimpleOrder (Subrepresentation ρ) := inferInstanceAs ρ.IsIrreducible
    intro a b hab
    have ha : a.val = 0 := by omega
    have hb : b.val ≠ 0 := by omega
    simpa only [ha, ite_true, hb, ite_false] using (bot_lt_top : (⊥ : Subrepresentation ρ) < ⊤)
  first := rfl
  last := rfl

variable [TopologicalSpace G] [TopologicalSpace k]

structure TraceMatch (A : Catalogue) (ρ : Representation k G V) (w : ℤ)
    (B : Factors) (r : ℕ) where
  finite : FiniteDimensional k V
  labels : Fin r → A.Object
  cusp : ∀ i, A.unitaryCusp (labels i)
  positive : ∀ i, 0 < A.rank (labels i)
  pieces : ∀ i, G →* Matrix (Fin (A.rank (labels i))) (Fin (A.rank (labels i))) k
  sample : Set G
  dense : _root_.Dense sample
  left : Continuous fun g => LinearMap.trace k V (ρ g)
  right : Continuous fun g => ∑ i, (pieces i g).trace
  agree : ∀ g ∈ sample, LinearMap.trace k V (ρ g) = ∑ i, (pieces i g).trace
  motive : Fibres (finrank k V) B
  standard : ∀ i, Fibres (A.rank (labels i)) (A.data (labels i))
  trace : ∀ (p : Nat.Primes) (n : ℕ), 0 < n → n ≤ finrank k V →
    (motive p).moment n = radius w p ^ n * ∑ i, (standard i p).moment n
  infinity : ∀ s, B.scale s = ∏ i, (A.data (labels i)).scale (s - center w)

variable [T2Space k]

theorem TraceMatch.character (m : TraceMatch A ρ w B r) (g : G) :
    LinearMap.trace k V (ρ g) = ∑ i, (m.pieces i g).trace := by
  have he : Set.EqOn (fun u => LinearMap.trace k V (ρ u))
      (fun u => ∑ i, (m.pieces i u).trace) m.sample := fun _ h => m.agree _ h
  exact he.closure m.left m.right (m.dense g)

theorem TraceMatch.dimension [CharZero k] (m : TraceMatch A ρ w B r) :
    ∑ i, A.rank (m.labels i) = finrank k V := by
  let := m.finite
  apply Nat.cast_injective (R := k)
  simpa only [map_one, LinearMap.trace_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_sum]
    using (m.character 1).symm

end
end Level23.LineB.Baez
