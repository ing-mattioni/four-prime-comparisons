module
public import Level23.UnitarySimple

/-! Closed cyclic subspaces for local subgroups. -/
@[expose] public section
open UpperHalfPlane
namespace Level23.Adelic.Automorphic.Form
noncomputable section

/-- Each finite level element splits into its part at the selected places
and an element commuting with the whole local subgroup. The real group is
either included or commutes with the subgroup. -/
structure LocalSupport (S : Subgroup (G A)) : Prop where
  real : ∀ g : G ℝ, join g 1 ∈ S ∨ ∀ (s : G A), s ∈ S → Commute s (join g 1)
  split : ∀ k : K1, ∃ l : K1, inc l ∈ S ∧
    ∀ (s : G A), s ∈ S → Commute s ((inc l)⁻¹ * inc k)

theorem LocalSupport.finite {S : Subgroup (G A)}
    (hreal : ∀ (s : G A), s ∈ S → ∀ g : G ℝ, Commute s (join g 1))
    (hsplit : ∀ k : K1, ∃ l : K1, inc l ∈ S ∧
      ∀ (s : G A), s ∈ S → Commute s ((inc l)⁻¹ * inc k)) : LocalSupport S :=
  ⟨fun g => Or.inr (fun s hs => hreal s hs g),hsplit⟩

variable (B : Form) (S : Subgroup (G A))

def localSpace : Submodule ℂ B.H :=
  (Submodule.span ℂ (Set.range fun s : S => B.π s B.vector)).topologicalClosure

theorem local_closed : IsClosed (B.localSpace S : Set B.H) :=
  Submodule.isClosed_topologicalClosure _

theorem local_contains (g : G A) (hg : g ∈ S) : B.π g B.vector ∈ B.localSpace S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨g,hg⟩,rfl⟩)

theorem local_vector : B.vector ∈ B.localSpace S := by
  simpa using B.local_contains S 1 S.one_mem

theorem local_minimal (W : Submodule ℂ B.H) (hc : IsClosed (W : Set B.H))
    (hw : ∀ (g : G A), g ∈ S → B.π g B.vector ∈ W) :
    B.localSpace S ≤ W := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
  rintro _ ⟨g,rfl⟩
  exact hw g g.property

def Stable (W : Submodule ℂ B.H) : Prop :=
  ∀ (g : G A), g ∈ S → ∀ v ∈ W, B.π g v ∈ W

theorem mul_act (g h : G A) (v : B.H) :
    B.π (g*h) v = B.π g (B.π h v) := by rw [map_mul]; rfl

private theorem preserves_span {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type} (x : ι → E) (U : E ≃ₗᵢ[ℂ] E) (hu : ∀ i, ∃ j, U (x i) = x j) :
    ∀ v ∈ (Submodule.span ℂ (Set.range x)).topologicalClosure,
      U v ∈ (Submodule.span ℂ (Set.range x)).topologicalClosure := by
  let V := (Submodule.span ℂ (Set.range x)).topologicalClosure
  let W := V.comap U.toLinearEquiv.toLinearMap
  have hc : IsClosed (W : Set E) := (Submodule.isClosed_topologicalClosure _).preimage U.continuous
  intro v hv
  suffices hs : V ≤ W from hs hv
  apply Submodule.topologicalClosure_minimal _ _ hc
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := hu i
  change U (x i) ∈ V
  rw [hj]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self j))

theorem local_stable : B.Stable S (B.localSpace S) := by
  intro g hg
  refine preserves_span (fun h : S => B.π h B.vector) (B.π g) ?_
  intro h
  exact ⟨⟨g*h,S.mul_mem hg h.property⟩,(B.mul_act g h B.vector).symm⟩

theorem centralizer_scalar (g : G A)
    (hc : ∀ (s : G A), s ∈ S → Commute s g) (a : ℂ)
    (ha : B.π g B.vector = a • B.vector)
    (v : B.H) (hv : v ∈ B.localSpace S) : B.π g v = a • v := by
  let T : B.H →L[ℂ] B.H :=
    (B.π g).toContinuousLinearEquiv.toContinuousLinearMap - a • ContinuousLinearMap.id ℂ _
  have he (s : G A) (hs : s ∈ S) : B.π s B.vector ∈ T.ker := by
    change B.π g (B.π s B.vector) - a • B.π s B.vector = 0
    rw [← mul_act,← (hc s hs).eq,mul_act,ha,map_smul,sub_self]
  exact sub_eq_zero.mp (B.local_minimal S T.ker T.isClosed_ker he hv)

theorem local_projection (W : Submodule ℂ B.H) [W.HasOrthogonalProjection]
    (hw : B.Stable S W) (g : G A) (hg : g ∈ S) (v : B.H) :
    W.starProjection (B.π g v) = B.π g (W.starProjection v) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hw _ hg _ (W.starProjection_apply_mem _)
  · intro w h
    let u := B.π g⁻¹ w
    have hu : u ∈ W := hw _ (S.inv_mem hg) _ h
    have he : B.π g u = w := by
      change B.U g (B.U g⁻¹ w) = w
      rw [← U_mul,mul_inv_cancel,U_one]
    rw [← he,← map_sub,LinearIsometryEquiv.inner_map_map]
    exact Submodule.starProjection_inner_eq_zero _ _ hu

end
end Level23.Adelic.Automorphic.Form
