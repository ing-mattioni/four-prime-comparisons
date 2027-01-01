module
public import Level23.GeoBridgeSimple

/-! Artin summands of any finite G-set. Their primitive correspondences
give simple images in all characteristic-zero realization fields. -/
@[expose] public section
open Level23.ArtinMotive
namespace Level23.LineB.Corner
noncomputable section

variable {G X k K : Type*} [Group G] [Field k] [Field K]
  [Fintype X] [DecidableEq X] (σ : G →* Equiv.Perm X)

def action (k : Type*) [Field k] (g : G) : Matrix X X k :=
  LinearMap.toMatrixAlgEquiv' (hZero k σ g)

theorem action_extend (i : k →+* K) (g : G) :
    i.mapMatrix (action σ k g) = action σ K g := by
  let _ := i.toAlgebra
  exact Descent.perm_matrix_extend (σ := σ) (K := K) k g

/-- An idempotent on an Artin permutation space. Its endomorphisms are
the corner of the algebra of invariant correspondences. -/
structure Piece (k : Type*) [Field k] where
  p : Matrix X X k
  idem : IsIdempotentElem p
  equivariant : ∀ g, Commute p (action σ k g)

variable {σ}

namespace Piece
variable (P : Piece σ k)

def Simple : Prop := Primitive (action σ k) P.p

def op : Module.End k (X → k) := Matrix.toLinAlgEquiv' P.p

theorem idempotent : IsIdempotentElem P.op := P.idem.map Matrix.toLinAlgEquiv'

theorem intertwines (g : G) : Commute P.op (hZero k σ g) := by
  have he := (P.equivariant g).map Matrix.toLinAlgEquiv'
  rw [action,Matrix.toLinAlgEquiv'_toMatrixAlgEquiv'] at he
  exact he

def part : Subrepresentation (hZero k σ) where
  toSubmodule := LinearMap.range P.op
  apply_mem_toSubmodule := image_invariant P.intertwines

abbrev image := P.part.toSubmodule
abbrev rep := P.part.toRepresentation

theorem part_iff [CharZero k] :
    SimplePart (hZero k σ) P.image ↔ P.Simple := by
  change SimplePart (hZero k σ) (LinearMap.range P.op) ↔ _
  rw [simple_iff _ P.idempotent P.intertwines]
  constructor
  · intro h
    have hh := transport LinearMap.toMatrixAlgEquiv'.toRingEquiv h
    change Primitive (action σ k) (LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' P.p)) at hh
    rw [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv'] at hh
    exact hh
  intro h
  have hh := transport Matrix.toLinAlgEquiv'.toRingEquiv h
  change Primitive (fun g => Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' (hZero k σ g))) P.op at hh
  simp only [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv'] at hh
  exact hh

def extend (i : k →+* K) : Piece σ K where
  p := i.mapMatrix P.p
  idem := P.idem.map _
  equivariant g := by
    rw [← action_extend σ i]
    exact (P.equivariant g).map i.mapMatrix

theorem simple_iff_extend [IsAlgClosed k] (i : k →+* K) :
    (P.extend i).Simple ↔ P.Simple := by
  have h : (fun g => i.mapMatrix (action σ k g)) = action σ K :=
    funext (action_extend σ i)
  have he := invariant i (action σ k) P.p
  rw [h] at he
  exact he

theorem simple_part [IsAlgClosed k] [CharZero K] (i : k →+* K) :
    SimplePart (hZero K σ) (P.extend i).image ↔ P.Simple :=
  (P.extend i).part_iff.trans (P.simple_iff_extend i)

theorem rank_trace : P.p.trace = (Module.finrank k P.image : k) :=
  (Matrix.trace_toLin'_eq P.p).symm.trans ((LinearMap.isProj_range_iff_isIdempotentElem P.op).mpr P.idempotent).trace

theorem rank_extend [CharZero K] (i : k →+* K) :
    Module.finrank K (P.extend i).image = Module.finrank k P.image := by
  apply Nat.cast_injective (R := K)
  rw [← (P.extend i).rank_trace,← map_natCast i,← P.rank_trace]
  change (i.mapMatrix P.p).trace = i P.p.trace
  simp [Matrix.trace]

end Piece
end
end Level23.LineB.Corner
