module
public import Level23.UniHilbOrbit
public import Level23.UnitaryCyclic
public import Level23.UnitaryStrong
public import Level23.UnitaryReduction

/-!
The Hilbert completion of the span of adelic translates, in the norm
specified by an invariant positive definite Petersson form.
-/
@[expose] public section
open scoped ComplexConjugate InnerProductSpace
open UniformSpace
namespace Level23.Adelic.Uniform
noncomputable section

/-- Invariant inner product on the actual orbit span. Its matrix coefficients
are continuous for the adelic topology on the group. -/
structure Form (D : Datum) where
  B : (space D) → (space D) → ℂ
  symm : ∀ f h, conj (B h f) = B f h
  add : ∀ f h v, B (f+h) v = B f v + B h v
  smul : ∀ f h (a : ℂ), B (a • f) h = conj a * B f h
  positive : ∀ f, f ≠ 0 → 0 < (B f f).re
  invariant : ∀ f h g, B ((action D) g f) ((action D) g h) = B f h
  coeff : ∀ f h, Continuous (fun g => B f ((action D) g h))

namespace Form
open scoped Topology
open Filter
variable {D : Datum} (B : Form D)

/-- A type copy avoids confounding the norm topology with pointwise
convergence in the ambient space of all complex-valued functions. -/
def Pre (_ : Form D) : Type := ↥(space D)

instance : AddCommGroup B.Pre := inferInstanceAs (AddCommGroup (space D))
instance : Module ℂ B.Pre := inferInstanceAs (Module ℂ (space D))

/-- Algebraic identification before completion. -/
def idPre : (space D) ≃ₗ[ℂ] B.Pre := LinearEquiv.refl ℂ (space D)

theorem zero_left (f : (space D)) : B.B 0 f = 0 := by
  simpa using B.smul f f 0

@[instance_reducible] def core : InnerProductSpace.Core ℂ B.Pre where
  inner f h := B.B (B.idPre.symm f) (B.idPre.symm h)
  conj_inner_symm f h := B.symm _ _
  add_left f h v := B.add _ _ _
  smul_left f h a := B.smul _ _ _
  re_inner_nonneg f := by
    change 0 ≤ (B.B (B.idPre.symm f) (B.idPre.symm f)).re
    by_cases h : B.idPre.symm f = 0
    · simp [h,B.zero_left]
    exact (B.positive _ h).le
  definite f hf := by
    by_contra hn
    have h := B.positive (B.idPre.symm f) (by simpa using hn)
    change B.B (B.idPre.symm f) (B.idPre.symm f) = 0 at hf
    rw [hf] at h
    exact lt_irrefl _ h

instance : NormedAddCommGroup B.Pre := B.core.toNormedAddCommGroup
instance : InnerProductSpace ℂ B.Pre := InnerProductSpace.ofCore B.core.toCore

/-- The completion with respect to the Petersson norm. -/
abbrev H := Completion B.Pre

def embed : (space D) →ₗ[ℂ] B.H :=
  (Completion.toComplₗᵢ : B.Pre →ₗᵢ[ℂ] B.H).toLinearMap.comp B.idPre.toLinearMap

theorem inner_embed (f h : (space D)) :
    inner ℂ (B.embed f) (B.embed h) = B.B f h :=
  Completion.inner_coe (B.idPre f) (B.idPre h)

theorem injective : Function.Injective B.embed :=
  (Completion.toComplₗᵢ : B.Pre →ₗᵢ[ℂ] B.H).injective.comp B.idPre.injective

theorem dense : DenseRange B.embed :=
  (Completion.denseRange_coe (α := B.Pre)).comp B.idPre.surjective.denseRange
    (Completion.continuous_coe B.Pre)

def vector : B.H := B.embed (generator D)
theorem vector_ne_zero : B.vector ≠ 0 :=
  fun h => generator_ne_zero D (B.injective (h.trans (map_zero B.embed).symm))



/-- Right translations preserve the pre-Hilbert norm. -/
def preAct (g : G A) : B.Pre →ₗᵢ[ℂ] B.Pre where
  toLinearMap := B.idPre.toLinearMap.comp (((action D) g).comp B.idPre.symm.toLinearMap)
  norm_map' f := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) f]
    exact congrArg (fun z : ℂ => Real.sqrt z.re)
      (B.invariant (B.idPre.symm f) (B.idPre.symm f) g)

def U (g : G A) : B.H →ₗᵢ[ℂ] B.H := (B.preAct g).completion

theorem U_embed (g : G A) (f : (space D)) : B.U g (B.embed f) = B.embed ((action D) g f) :=
  (B.preAct g).completion_apply_coe (B.idPre f)

theorem U_one (x : B.H) : B.U 1 x = x := by
  refine B.dense.induction_on x (isClosed_eq (B.U 1).continuous continuous_id) ?_
  intro f
  simp [U_embed]

theorem U_mul (g h : G A) (x : B.H) : B.U (g*h) x = B.U g (B.U h x) := by
  refine B.dense.induction_on x
    (isClosed_eq (B.U (g*h)).continuous ((B.U g).continuous.comp (B.U h).continuous)) ?_
  intro f
  simp [U_embed]

theorem U_onto (g : G A) : Function.Surjective (B.U g) := fun x =>
  ⟨B.U g⁻¹ x,by rw [← U_mul,mul_inv_cancel,U_one]⟩

/-- The unitary representation of the full adelic general linear group. -/
def π : G A →* (B.H ≃ₗᵢ[ℂ] B.H) where
  toFun g := LinearIsometryEquiv.ofSurjective (B.U g) (B.U_onto g)
  map_one' := by ext x; exact B.U_one x
  map_mul' g h := by ext x; exact B.U_mul g h x

theorem π_embed (g : G A) (f : (space D)) : B.π g (B.embed f) = B.embed ((action D) g f) :=
  B.U_embed g f

theorem π_vector (g : G A) : B.π g B.vector = B.embed ((action D) g (generator D)) :=
  B.π_embed g (generator D)

theorem matrix_coeff (g : G A) (f h : (space D)) :
    inner ℂ (B.embed f) (B.π g (B.embed h)) = B.B f ((action D) g h) := by
  rw [π_embed,inner_embed]




/-- Membership of the orbit suffices to obtain the whole Hilbert space. -/
theorem cyclic (W : Submodule ℂ B.H) (hc : IsClosed (W : Set B.H))
    (hw : ∀ g, B.π g B.vector ∈ W) : W = ⊤ := by
  apply top_unique
  intro x _
  refine B.dense.induction_on (p := fun v => v ∈ W) x hc ?_
  rintro ⟨f,hf⟩
  change f ∈ Submodule.span ℂ (Set.range fun g => regular g D.lift) at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g,rfl⟩ := hf
    have := hw g
    rw [π_vector] at this
    exact this
  | zero =>
    change B.embed 0 ∈ W
    rw [map_zero]
    exact W.zero_mem
  | add f h hf hh ih iih =>
    change B.embed ((⟨f,hf⟩ : (space D)) + ⟨h,hh⟩) ∈ W
    rw [map_add]
    exact W.add_mem ih iih
  | smul a f hf ih =>
    change B.embed (a • (⟨f,hf⟩ : (space D))) ∈ W
    rw [map_smul]
    exact W.smul_mem a ih

def Invariant (W : Submodule ℂ B.H) : Prop :=
  ∀ (g : G A) (v : B.H), v ∈ W → B.π g v ∈ W

def Irreducible : Prop :=
  ∀ W : Submodule ℂ B.H, IsClosed (W : Set B.H) → B.Invariant W → W = ⊥ ∨ W = ⊤

def Commutes (T : B.H →L[ℂ] B.H) : Prop :=
  ∀ (g : G A) (v : B.H), T (B.π g v) = B.π g (T v)

theorem projection_commutes (W : Submodule ℂ B.H) [W.HasOrthogonalProjection]
    (hw : B.Invariant W) : B.Commutes W.starProjection := by
  intro g v
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hw _ _ (W.starProjection_apply_mem _)
  · intro w h
    let u := B.π g⁻¹ w
    have hu : u ∈ W := hw _ _ h
    have he : B.π g u = w := by
      change B.U g (B.U g⁻¹ w) = w
      rw [← U_mul,mul_inv_cancel,U_one]
    rw [← he,← map_sub,LinearIsometryEquiv.inner_map_map]
    exact Submodule.starProjection_inner_eq_zero _ _ hu

/-- Any bounded intertwiner is determined by the image of the cyclic vector. -/
theorem commutes_ext {T S : B.H →L[ℂ] B.H} (ht : B.Commutes T) (hs : B.Commutes S)
    (he : T B.vector = S B.vector) : T = S := by
  let W := (T - S).ker
  have hc : IsClosed (W : Set B.H) := (T - S).isClosed_ker
  have hw : ∀ g, B.π g B.vector ∈ W := by
    intro g
    change T (B.π g B.vector) - S (B.π g B.vector) = 0
    rw [ht,hs,he,sub_self]
  have h := B.cyclic W hc hw
  ext v
  have : v ∈ W := h.symm ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ B.H))
  exact sub_eq_zero.mp this

theorem irreducible_of_commutant
    (hs : ∀ T : B.H →L[ℂ] B.H, B.Commutes T → ∃ a : ℂ, T B.vector = a • B.vector) :
    B.Irreducible := by
  intro W hc hw
  let _ : CompleteSpace W := hc.completeSpace_coe
  have hp := B.projection_commutes W hw
  obtain ⟨a,ha⟩ := hs _ hp
  by_cases h : a = 0
  · left
    have hz : W.starProjection = 0 :=
      B.commutes_ext hp (fun g v => by simp) (by simp [ha,h])
    apply bot_unique
    intro v hv
    have he := W.starProjection_mem_subspace_eq_self ⟨v,hv⟩
    rw [hz] at he
    exact (Submodule.mem_bot ℂ).mpr he.symm
  · right
    have hm := W.starProjection_apply_mem B.vector
    rw [ha] at hm
    have hv : B.vector ∈ W := by simpa [smul_smul,h] using W.smul_mem a⁻¹ hm
    exact B.cyclic W hc (fun g => hw _ _ hv)




/-- On the dense subspace, weak continuity implies norm continuity by unitarity. -/
theorem continuous_embed (f : (space D)) :
    Continuous (fun g => B.π g (B.embed f)) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun h => dist (B.π h (B.embed f)) (B.π g (B.embed f))) := by
    have he (h) : dist (B.π h (B.embed f)) (B.π g (B.embed f)) =
        Real.sqrt (‖B.embed f‖ ^ 2 - 2 * (B.B ((action D) g f) ((action D) h f)).re +
          ‖B.embed f‖ ^ 2) := by
      rw [dist_comm,dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),norm_sub_sq (𝕜 := ℂ),
        LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,π_embed,π_embed,inner_embed]
      rfl
    simp_rw [he]
    exact ((continuous_const.sub (continuous_const.mul
      (Complex.continuous_re.comp (B.coeff ((action D) g f) f)))).add continuous_const).sqrt
  exact hc.tendsto' _ _ (dist_self _)

/-- Strong continuity on the Hilbert completion. -/
theorem strong (v : B.H) : Continuous (fun g => B.π g v) := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε,hε,he⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨f,hf⟩ := B.dense.exists_dist_lt v hε
  refine ⟨_,B.continuous_embed f,fun g => he ?_⟩
  rw [LinearIsometryEquiv.dist_map]
  exact hf

/-- Joint continuity is a consequence of strong continuity and the isometry law. -/
theorem joint : Continuous (fun p : G A × B.H => B.π p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g,v⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ : ∀ᶠ x : G A × B.H in 𝓝 (g,v), dist (B.π x.1 v) (B.π g v) < ε/2 :=
    Metric.tendsto_nhds.mp (((B.strong v).comp continuous_fst).tendsto (g,v)) _ (half_pos hε)
  have h₂ : ∀ᶠ x : G A × B.H in 𝓝 (g,v), dist x.2 v < ε/2 :=
    Metric.tendsto_nhds.mp (continuous_snd.tendsto (g,v)) _ (half_pos hε)
  filter_upwards [h₁,h₂] with x hx hy
  refine lt_of_le_of_lt (dist_triangle _ (B.π x.1 v) _) ?_
  rw [LinearIsometryEquiv.dist_map]
  exact lt_of_lt_of_eq (add_lt_add hy hx) (add_halves ε)


open UpperHalfPlane NumberField

/-- Unitary central character on every vector of the completion. -/
theorem center (u : Aˣ) (x : B.H) :
    B.π (scalar2 u) x = D.ω (QuotientGroup.mk u) • x := by
  refine B.dense.induction_on x (isClosed_eq (B.π _).continuous
    (continuous_const_smul _ : Continuous (fun x : B.H => D.ω (QuotientGroup.mk u) • x))) ?_
  intro f
  rw [π_embed,central_character D,map_smul]


theorem vector_level (k : G A) (ha : arch k = 1) (hk : finitePart k ∈ LevelN.K1 D.N) :
    B.π k B.vector = B.vector := by
  rw [π_vector,fixed D k ha hk,vector]

theorem vector_weight (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
    B.π (join k 1) B.vector = ((Real.sqrt k.det.val : ℂ) / denom k I) • B.vector := by
  rw [π_vector,weight_one D k hp hk,map_smul,vector]

theorem scalar_on_dual {v : B.H} (g : G A) (a : ℂ)
    (ha : B.π g B.vector = a • B.vector)
    (hv : B.π g v = a • v) (u : B.H) :
    inner ℂ v (B.π g u) = a * inner ℂ v u := by
  have h : ‖a‖ = 1 := by
    have H := congrArg norm ha
    rw [LinearIsometryEquiv.norm_map,norm_smul] at H
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr B.vector_ne_zero)
      (H.symm.trans (one_mul _).symm)
  have he : a * conj a = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
    norm_num
  have hi := (B.π g).inner_map_map v u
  rw [hv,inner_smul_left] at hi
  rw [← hi,← mul_assoc,he,one_mul]

/-- Every functional vanishing on the cyclic orbit vanishes identically. -/
theorem total (L : B.H →L[ℂ] ℂ) (h : ∀ g, L (B.π g B.vector) = 0) (u : B.H) :
    L u = 0 := by
  have he := B.cyclic L.ker L.isClosed_ker h
  change u ∈ L.ker
  rw [he]; trivial

/-- The archimedean mean-value statement required here. -/
def ArchMean : Prop :=
  ∀ (g : G ℝ) (w : G F) (L : B.H →L[ℂ] ℂ),
    (∀ k : G ℝ, 0 < k.det.val → k • I = I → ∀ u,
      L (B.π (join k 1) u) = ((Real.sqrt k.det.val : ℂ) / denom k I) * L u) →
    L (B.π (join 1 w) B.vector) = 0 →
    L (B.π (join g w) B.vector) = 0

end Form
end
end Level23.Adelic.Uniform
