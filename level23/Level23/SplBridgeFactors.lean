module
public import Level23.SplBridgeProjection
public import Level23.SplBridgeRestricted

/-! The Euler polynomial on actual inertia invariants is computed by
an ambient matrix. The group may be infinite and the subgroup need not
be normal in the full group. -/
@[expose] public section
open Module Representation Level23.ArtinMotive
open scoped Classical
namespace Level23.LineB.Corner.Piece
noncomputable section

variable {G X k : Type*} [Group G] [Field k]
  [Fintype X] [DecidableEq X] {σ : G →* Equiv.Perm X}
  (P : Piece σ k) (I : Subgroup G)

def meanMatrix (k : Type*) [Field k] (J : Subgroup (Equiv.Perm X)) : Matrix X X k :=
  (Fintype.card J : k)⁻¹ • ∑ t : J, action J.subtype k t

def projector : Matrix X X k := P.p * meanMatrix k (I.map σ)

def euler (g : G) : Polynomial k := (action σ k g * P.projector I).charpolyRev

theorem meanMatrix_eq (J : Subgroup (Equiv.Perm X)) :
    Matrix.toLinAlgEquiv' (meanMatrix k J) = mean k J := by
  simp only [meanMatrix,mean,action,map_smul,map_sum,Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']

variable [CharZero k]

theorem projector_eq :
    Matrix.toLinAlgEquiv' (P.projector I) = (P.includeFixed I).comp (P.projectFixed I) := by
  rw [P.ambient_projector,projector,map_mul,meanMatrix_eq]
  rfl

omit [CharZero k] in
theorem stable {g : G} (hg : g ∈ Subgroup.normalizer I) (x : P.image)
    (hx : x ∈ P.fixed I) : P.rep g x ∈ P.fixed I := by
  intro t
  have ht := (Subgroup.mem_normalizer_iff''.mp hg t.val).mp t.property
  have he : P.rep (g⁻¹ * t.val * g) x = x := hx ⟨_,ht⟩
  change P.rep t.val (P.rep g x) = P.rep g x
  conv_rhs => rw [← he]
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul]
  congr 2
  group

theorem fixed_rank : (P.projector I).trace = (finrank k (P.fixed I) : k) := by
  rw [← Matrix.trace_toLin'_eq]
  change LinearMap.trace k _ (Matrix.toLinAlgEquiv' (P.projector I)) = _
  rw [P.projector_eq]
  exact Local.trace_image (k := k) (V := X → k) (W := P.fixed I)
    (P.projectFixed I) (P.includeFixed I) (P.left_inverse I)

theorem euler_eq (g : G) (hg : ∀ x ∈ P.fixed I, P.rep g x ∈ P.fixed I) :
    P.euler I g = Local.factor P.rep I g hg := by
  rw [euler,← Matrix.reverse_charpoly,← Matrix.charpoly_toLin']
  change (Matrix.toLinAlgEquiv' (action σ k g * P.projector I)).charpoly.reverse = _
  rw [map_mul,P.projector_eq,action,Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  have hi : (hZero k σ g).comp (P.includeFixed I) =
      (P.includeFixed I).comp ((P.rep g).restrict hg) := LinearMap.ext (fun _ => rfl)
  exact Local.on_fixed (k := k) (V := X → k) (W := P.image) P.rep I
    (P.projectFixed I) (P.includeFixed I) (P.left_inverse I)
    (hZero k σ g) g hg hi

theorem lift_independent {g h : G} (hg : g ∈ Subgroup.normalizer I)
    (hh : h ∈ Subgroup.normalizer I) (he : g⁻¹ * h ∈ I) :
    P.euler I g = P.euler I h := by
  rw [P.euler_eq I g (P.stable I hg),P.euler_eq I h (P.stable I hh)]
  exact Local.factor_independent P.rep I _ _ he

end
end Level23.LineB.Corner.Piece
