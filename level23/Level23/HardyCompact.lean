module
public import Level23.HardyAdmissible
public import Level23.HardyTypes

/-! Admissibility for the actual determinant-one stabilizer of i.
A rotation R(t) is a positive scalar times its determinant-one normalization. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold InnerProductSpace ComplexConjugate
namespace Level23.Adelic.Automorphic
open Form Arch
noncomputable section

theorem scalar_infinity_positive (r : ℝˣ) (hr : 0 < r.val) (v : Hardy) :
    infinityAction (scalar2 r) v = v := by
  have hc : ∀ s ∈ realInc.range, Commute s (realInc (scalar2 r)) := by
    rintro _ ⟨g,rfl⟩
    change realInc g * realInc (scalar2 r) = realInc (scalar2 r) * realInc g
    rw [← map_mul,← map_mul,show scalar2 r * g = g * scalar2 r from
      Matrix.GeneralLinearGroup.scalar_commute _ _]
  have hw : weight (scalar2 r) = 1 := by
    rw [weight,det_s,Real.sqrt_sq hr.le,scalar2,denom_scalar,div_self (by exact_mod_cast r.ne_zero)]
  have he : petersson.π (realInc (scalar2 r)) petersson.vector = (1 : ℂ) • petersson.vector := by
    change petersson.archRep (scalar2 r) petersson.vector = _
    rw [rep_rotation _ _ (det_s_pos r) (glScalar_smul _ _),hw]
  have hm := hardyEmbedding_mem v
  rw [realCyclic_eq_local] at hm
  have H := petersson.centralizer_scalar realInc.range _ hc 1 he _ hm
  rw [one_smul] at H
  apply hardyEmbedding.injective
  rw [hardyEmbedding_intertwines]
  exact H

def rotNorm (t : ℝ) : ℝˣ :=
  Units.mk0 (Real.sqrt (rot t).det.val) (Real.sqrt_pos.mpr (rot_pos _)).ne'

def compactRot (t : ℝ) : G ℝ := rot t * scalar2 (rotNorm t)⁻¹

theorem compactRot_det (t : ℝ) : (compactRot t).det = 1 := by
  apply Units.ext
  rw [compactRot,map_mul,Units.val_mul,det_s,Units.val_inv_eq_inv_val,inv_pow]
  change (rot t).det.val * ((Real.sqrt (rot t).det.val)^2)⁻¹ = 1
  rw [Real.sq_sqrt (rot_pos t).le,mul_inv_cancel₀ (rot t).det.ne_zero]

theorem compactRot_I (t : ℝ) : compactRot t • I = I := by
  rw [compactRot,mul_smul,scalar2,glScalar_smul,rot_I]

theorem compactRot_action (t : ℝ) (v : Hardy) :
    infinityAction (compactRot t) v = infinityAction (rot t) v := by
  rw [compactRot,map_mul]
  change infinityAction (rot t) (infinityAction (scalar2 (rotNorm t)⁻¹) v) = _
  rw [scalar_infinity_positive]
  rw [Units.val_inv_eq_inv_val]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (rot_pos t))

theorem infinity_admissible (χ : G ℝ → ℂ) (W : Submodule ℂ Hardy)
    (hw : ∀ k : G ℝ, k.det = 1 → k • I = I → ∀ v ∈ W, infinityAction k v = χ k • v) :
    FiniteDimensional ℂ W ∧ Module.finrank ℂ W ≤ 1 := by
  have hs : W ≤ rotationSpace (χ ∘ compactRot) := by
    intro v hv t
    rw [← compactRot_action,hw _ (compactRot_det t) (compactRot_I t) v hv]
    rfl
  obtain ⟨T,hT⟩ := rotation_embedding (χ ∘ compactRot)
  let L : W →ₗ[ℂ] ℂ := T.comp (Submodule.inclusion hs)
  have hL : Function.Injective L := hT.comp (Submodule.inclusion_injective hs)
  exact ⟨FiniteDimensional.of_injective L hL,by simpa using LinearMap.finrank_le_finrank_of_injective hL⟩

end
end Level23.Adelic.Automorphic
