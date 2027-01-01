module
public import Level23.UniHilbAction
public import Level23.UnitaryUniqueness

/-! The closed cyclic representation cut out by any group mapping to the
adelic group. This works uniformly at both real and finite places. -/
@[expose] public section
namespace Level23.Adelic.Uniform.Form
noncomputable section

variable {D : Datum} (B : Form D)

def pure : B.H := (‖B.vector‖ : ℂ)⁻¹ • B.vector

theorem norm_pure : ‖B.pure‖ = 1 := by
  rw [pure,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr B.vector_ne_zero)]

theorem recover_vector : (‖B.vector‖ : ℂ) • B.pure = B.vector := by
  rw [pure,smul_smul,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr B.vector_ne_zero),
    one_smul]

variable {Γ : Type} [Group Γ] (ι : Γ →* G A)

def subspace : Submodule ℂ B.H :=
  (Submodule.span ℂ (Set.range fun g => B.π (ι g) B.pure)).topologicalClosure

theorem sub_closed : IsClosed (B.subspace ι : Set B.H) :=
  Submodule.isClosed_topologicalClosure _

instance : CompleteSpace (B.subspace ι) := (B.sub_closed ι).completeSpace_coe

theorem submem (g : Γ) : B.π (ι g) B.pure ∈ B.subspace ι :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self g))

theorem pure_mem : B.pure ∈ B.subspace ι := by simpa using B.submem ι 1

theorem vector_mem : B.vector ∈ B.subspace ι :=
  B.recover_vector ▸ (B.subspace ι).smul_mem (‖B.vector‖ : ℂ) (B.pure_mem ι)

def unit : B.subspace ι := ⟨B.pure,B.pure_mem ι⟩

theorem norm_unit : ‖B.unit ι‖ = 1 := B.norm_pure

theorem sub_minimal (W : Submodule ℂ B.H) (hc : IsClosed (W : Set B.H))
    (hw : ∀ g, B.π (ι g) B.pure ∈ W) :
    B.subspace ι ≤ W := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
  rintro _ ⟨g,rfl⟩
  exact hw g

theorem orbit_mul (g h : Γ) (u : B.H) :
    B.π (ι (g*h)) u = B.π (ι g) (B.π (ι h) u) := by
  rw [map_mul,map_mul]; rfl

theorem orbit_one (u : B.H) : B.π (ι 1) u = u := by simp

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

theorem sub_stable (g : Γ) (x : B.H) (hx : x ∈ B.subspace ι) :
    B.π (ι g) x ∈ B.subspace ι := by
  refine preserves_span (fun h => B.π (ι h) B.pure) (B.π (ι g)) ?_ x hx
  intro h
  exact ⟨g*h,(B.orbit_mul ι g h B.pure).symm⟩

theorem sub_centralizer_scalar (g : G A) (hc : ∀ s, Commute (ι s) g) (a : ℂ)
    (ha : B.π g B.pure = a • B.pure) (v : B.H) (hv : v ∈ B.subspace ι) :
    B.π g v = a • v := by
  let T : B.H →L[ℂ] B.H :=
    (B.π g).toContinuousLinearEquiv.toContinuousLinearMap - a • ContinuousLinearMap.id ℂ _
  have he (s : Γ) : B.π (ι s) B.pure ∈ T.ker := by
    change (B.π g * B.π (ι s)) B.pure - a • B.π (ι s) B.pure = 0
    rw [← map_mul,← (hc s).eq,map_mul]
    change B.π (ι s) (B.π g B.pure) - _ = _
    rw [ha,map_smul,sub_self]
  exact sub_eq_zero.mp (B.sub_minimal ι T.ker T.isClosed_ker he hv)

def subIso (g : Γ) : B.subspace ι ≃ₗᵢ[ℂ] B.subspace ι where
  toFun x := ⟨B.π (ι g) x.val,B.sub_stable ι g x.val x.property⟩
  invFun x := ⟨B.π (ι g⁻¹) x.val,B.sub_stable ι g⁻¹ x.val x.property⟩
  left_inv x := Subtype.ext (show B.π (ι g⁻¹) (B.π (ι g) x.val) = x.val by
    rw [← orbit_mul,inv_mul_cancel,orbit_one])
  right_inv x := Subtype.ext (show B.π (ι g) (B.π (ι g⁻¹) x.val) = x.val by
    rw [← orbit_mul,mul_inv_cancel,orbit_one])
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (map_smul (B.π (ι g)) c x.val)
  norm_map' x := (B.π (ι g)).norm_map _

def subaction : Γ →* (B.subspace ι ≃ₗᵢ[ℂ] B.subspace ι) where
  toFun := B.subIso ι
  map_one' := by apply LinearIsometryEquiv.ext; intro x; exact Subtype.ext (B.orbit_one ι x.val)
  map_mul' g h := by apply LinearIsometryEquiv.ext; intro x; exact Subtype.ext (B.orbit_mul ι g h x.val)

theorem subaction_apply (g : Γ) (x : B.subspace ι) :
    (B.subaction ι g x).val = B.π (ι g) x.val := rfl

theorem subaction_continuous [TopologicalSpace Γ] (hi : Continuous ι) :
    Continuous (fun p : Γ × B.subspace ι => B.subaction ι p.1 p.2) := by
  apply (B.subspace ι).subtypeₗᵢ.isometry.isEmbedding.continuous_iff.mpr
  change Continuous (fun p : Γ × B.subspace ι => (B.subaction ι p.1 p.2).val)
  simp only [subaction_apply]
  have hc : Continuous (fun p : Γ × B.subspace ι => (ι p.1,p.2.val)) :=
    (hi.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hq := B.joint.comp hc
  exact hq

theorem sub_total (W : Submodule ℂ (B.subspace ι)) (hc : IsClosed (W : Set (B.subspace ι)))
    (hw : ∀ g, B.subaction ι g (B.unit ι) ∈ W) : W = ⊤ := by
  let V := W.map (B.subspace ι).subtype
  have hV : IsClosed (V : Set B.H) := (B.sub_closed ι).isClosedEmbedding_subtypeVal.isClosedMap _ hc
  have hle : B.subspace ι ≤ V := B.sub_minimal ι V hV
    (fun g => ⟨B.subaction ι g (B.unit ι),hw g,rfl⟩)
  apply top_unique
  intro v _
  obtain ⟨x,hx,he⟩ := hle v.property
  exact (show x = v from Subtype.ext he) ▸ hx

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem sub_equivalence [CompleteSpace E] (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (e : E)
    (he : ∀ W : Submodule ℂ E, IsClosed (W : Set E) → (∀ g, π g e ∈ W) → W = ⊤)
    (hc : ∀ g, inner ℂ e (π g e) = inner ℂ B.pure (B.π (ι g) B.pure)) :
    ∃! U : E ≃ₗᵢ[ℂ] B.subspace ι, U e = B.unit ι ∧
      ∀ g x, U (π g x) = B.subaction ι g (U x) :=
  Gram.cyclic_equivalence π (B.subaction ι) e (B.unit ι) he (B.sub_total ι) hc

theorem sub_irreducible (π : Γ →* (E ≃ₗᵢ[ℂ] E))
    (hi : ∀ W : Submodule ℂ E, IsClosed (W : Set E) →
      (∀ g x, x ∈ W → π g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (U : E ≃ₗᵢ[ℂ] B.subspace ι) (hu : ∀ g x, U (π g x) = B.subaction ι g (U x))
    (W : Submodule ℂ (B.subspace ι)) (hc : IsClosed (W : Set (B.subspace ι)))
    (hw : ∀ g x, x ∈ W → B.subaction ι g x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let V := W.comap U.toLinearEquiv.toLinearMap
  have hcV : IsClosed (V : Set E) := hc.preimage U.continuous
  have hsV (g : Γ) (x : E) (hx : x ∈ V) : π g x ∈ V := by
    change U (π g x) ∈ W
    rw [hu]
    exact hw g _ hx
  rcases hi V hcV hsV with h|h
  · left
    apply bot_unique
    intro x hx
    obtain ⟨v,rfl⟩ := U.surjective x
    have hv : v ∈ V := hx
    rw [h,Submodule.mem_bot] at hv
    rw [hv,map_zero]; exact Submodule.zero_mem _
  · right
    apply top_unique
    intro x _
    obtain ⟨v,rfl⟩ := U.surjective x
    exact (show v ∈ V by rw [h]; exact Submodule.mem_top)

end
end Level23.Adelic.Uniform.Form
