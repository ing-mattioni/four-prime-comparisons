module
public import Level23.UnitaryLine
public import Level23.UnitaryEigen

/-!
A weight-one, level-K₁ vector orthogonal to the lift is orthogonal to all
finite translates. Orthogonality to the remaining real translates suffices
for multiplicity one after Hilbert completion.
-/
@[expose] public section
open UpperHalfPlane
open scoped Manifold Classical ComplexConjugate
namespace Level23.Adelic.Automorphic.Form
noncomputable section
variable (B : Form)

/-- A finite-level functional only tests the average of a finite translate. -/
theorem finite_cancel
    (hh : ∀ x : G A, MDiff (fun z : ℍ => lift (x * point z) / (Real.sqrt z.im : ℂ)))
    (w : G F) (L : B.H →L[ℂ] ℂ)
    (hk : ∀ (k : K1) (u : B.H), L (B.π (inc k) u) = L u)
    (hv : L B.vector = 0) : L (B.π (join 1 w) B.vector) = 0 := by
  let f := translateFinite w
  have he (u) (hu : u ∈ images f) : L (B.embed u) = L (B.embed f) := by
    obtain ⟨k,rfl⟩ := (in_images f u).mp hu
    change L (B.embed (action (inc k) f)) = _
    rw [← π_embed,hk]
  have hz : L (B.embed (sweep f)) = 0 := by
    obtain ⟨c,hc⟩ := sweep_scalar hh w
    change L (B.embed (sweep (translateFinite w))) = _
    rw [hc,map_smul,map_smul,show B.embed generator = B.vector from rfl,hv,smul_zero]
  rw [sweep,map_sum,map_sum,Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul] at hz
  have hp : ((images f).card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (images_nonempty f)).ne'
  rw [π_vector]
  exact (mul_eq_zero.mp hz).resolve_left hp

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

/-- Only the level and weight relations are needed on the candidate
vector. In particular no unproved assertion about its regularity enters. -/
theorem one_dimensional
    (hh : ∀ x : G A, MDiff (fun z : ℍ => lift (x * point z) / (Real.sqrt z.im : ℂ)))
    (ha : B.ArchMean)
    (u : B.H) (hf : ∀ k : K1, B.π (inc k) u = u)
    (hw : ∀ k : G ℝ, 0 < k.det.val → k • I = I →
      B.π (join k 1) u = ((Real.sqrt k.det.val : ℂ) / denom k I) • u) :
    ∃ c : ℂ, u = c • B.vector := by
  let c := conj (inner ℂ u B.vector / inner ℂ B.vector B.vector)
  let v := u - c • B.vector
  let L : B.H →L[ℂ] ℂ := innerSL ℂ v
  have hv : L B.vector = 0 := by
    change inner ℂ (u - c • B.vector) B.vector = 0
    rw [inner_sub_left,inner_smul_left]
    have hn : inner ℂ B.vector B.vector ≠ 0 :=
      fun h => B.vector_ne_zero (inner_self_eq_zero.mp h)
    unfold c
    rw [starRingEnd_self_apply,div_mul_cancel₀ _ hn,sub_self]
  have hk (k : K1) (y : B.H) : L (B.π (inc k) y) = L y := by
    have H : B.π (inc k) v = v := by
      unfold v
      rw [map_sub,map_smul,hf,B.vector_spec.level (inc k) (arch_join 1 k) (by
        change finitePart (join 1 k) ∈ K1
        rw [finite_join]
        exact k.property)]
    exact (congrArg (fun z => inner ℂ z (B.π (inc k) y)) H.symm).trans
      ((B.π (inc k)).inner_map_map v y)
  have hr (k : G ℝ) (hp : 0 < k.det.val) (hk' : k • I = I) (y : B.H) :
      L (B.π (join k 1) y) = ((Real.sqrt k.det.val : ℂ) / denom k I) * L y := by
    apply B.scalar_on_dual _ _ (B.vector_spec.weight k hp hk') (v := v)
    unfold v
    rw [map_sub,map_smul,hw _ hp hk',B.vector_spec.weight _ hp hk',smul_sub,smul_comm c]
  have h (g : G A) : L (B.π g B.vector) = 0 := by
    rw [← join_parts g]
    exact ha _ _ L hr (B.finite_cancel hh _ L hk hv)
  exact ⟨c,sub_eq_zero.mp (inner_self_eq_zero.mp (B.total L h v))⟩

end
end Level23.Adelic.Automorphic.Form
