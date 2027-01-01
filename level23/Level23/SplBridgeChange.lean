module
public import Level23.SplBridgeFactors

/-! All inertia-fixed dimensions and reverse characteristic polynomials
are obtained by scalar extension from the coefficient field. -/
@[expose] public section
open Module Representation
open scoped Classical
namespace Level23.LineB.Corner.Piece
noncomputable section

variable {G X k K : Type*} [Group G] [Field k] [Field K]
  [Fintype X] [DecidableEq X] {σ : G →* Equiv.Perm X}
  (P : Piece σ k) (I : Subgroup G) (ι : k →+* K)

theorem meanMatrix_extend (J : Subgroup (Equiv.Perm X)) :
    ι.mapMatrix (meanMatrix k J) = meanMatrix K J := by
  have he : ∀ (c : k) (M : Matrix X X k), ι.mapMatrix (c • M) = (ι c) • ι.mapMatrix M := by
    intro c M
    ext a b
    change ι (c * M a b) = ι c * ι (M a b)
    rw [map_mul]
  simp only [meanMatrix,he,map_inv₀,map_natCast,map_sum,action_extend]

theorem projector_extend : ι.mapMatrix (P.projector I) = (P.extend ι).projector I := by
  rw [projector,map_mul,meanMatrix_extend]
  rfl

theorem euler_extend (g : G) : (P.extend ι).euler I g = (P.euler I g).map ι := by
  rw [euler,euler,← Local.charpoly_change,map_mul,action_extend,P.projector_extend]

variable [CharZero k] [CharZero K]

theorem fixed_extend : finrank K ((P.extend ι).fixed I) = finrank k (P.fixed I) := by
  apply Nat.cast_injective (R := K)
  rw [← fixed_rank,← map_natCast ι,← fixed_rank,← projector_extend]
  simp [Matrix.trace]

def defect := P.degree - finrank k (P.fixed I)

theorem defect_extend : (P.extend ι).defect I = P.defect I := by
  unfold defect degree
  rw [rank_extend,fixed_extend]

end
end Level23.LineB.Corner.Piece
