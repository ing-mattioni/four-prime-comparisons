module
public import Level23.HardyPetersson
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! The functions of both summands are holomorphic on the upper half-plane. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold InnerProductSpace ComplexConjugate
namespace Level23.Adelic.Automorphic
open Form
noncomputable section

theorem reflection_holomorphic (f : ℍ → ℂ) (hf : MDiff f) :
    MDiff (fun z : ℍ => conj (f (J • z))) := by
  intro z
  apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  have H := UpperHalfPlane.mdifferentiableAt_iff.mp (hf (J • z))
  rw [coe_J_smul] at H
  have H' := H.conj_conj
  rw [map_neg,starRingEnd_self_apply] at H'
  have hn : DifferentiableAt ℂ (fun u : ℂ => -u) (z : ℂ) := differentiableAt_id.neg
  refine (H'.comp (z : ℂ) hn).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with u hu
  have hu' : 0 < (conj (-u)).im := by simpa using hu
  simp only [Function.comp_apply,ofComplex_apply_of_im_pos hu,ofComplex_apply_of_im_pos hu']
  congr 2
  apply UpperHalfPlane.ext
  rw [coe_J_smul]
  exact (map_neg (starRingEnd ℂ) u).symm

theorem szego_left_holomorphic (f : Hardy) : MDiff (fun z : ℍ => f (false,z)) := by
  let L := innerSL ℂ (hardyEmbedding f)
  have he (z : ℍ) : f (false,z) = conj (L (petersson.wave (J • z))) := by
    change f (false,z) = conj ⟪hardyEmbedding f,petersson.wave (J • z)⟫_ℂ
    rw [← Sz_inner,← hardyEmbedding.inner_map_map,hardyEmbedding_sample,sample0,inner_conj_symm]
  simp_rw [he]
  exact reflection_holomorphic _ (petersson.wave_holomorphic weak_holomorphic L)

theorem szego_holomorphic (f : Hardy) (b : Bool) : MDiff (fun z : ℍ => f (b,z)) := by
  cases b
  · exact szego_left_holomorphic f
  · have he (z : ℍ) : infinityAction J f (false,z) = f (true,z) :=
      petersson.action_J weak_holomorphic false z f
    simp_rw [← he]
    exact szego_left_holomorphic _

end
end Level23.Adelic.Automorphic
