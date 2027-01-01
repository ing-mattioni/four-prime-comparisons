module
public import Level23.UnitaryGram

/-! The generators are total, so a continuous linear map is determined by their images. -/
@[expose] public section
open UniformSpace
namespace Level23.Gram.Kernel
noncomputable section

variable {ι : Type} (P : Kernel ι)

theorem total (W : Submodule ℂ P.Space) (hc : IsClosed (W : Set P.Space))
    (hw : ∀ i, P.generator i ∈ W) : W = ⊤ := by
  apply top_unique
  intro x _
  refine Completion.denseRange_coe.induction_on (p := fun v => v ∈ W) x hc ?_
  intro a
  obtain ⟨b,rfl⟩ := P.forget.symm.surjective a
  induction b using Finsupp.induction_linear with
  | zero =>
    rw [map_zero,Completion.coe_zero]
    exact W.zero_mem
  | add b c hb hc =>
    rw [map_add,Completion.coe_add]
    exact W.add_mem hb hc
  | single i c =>
    rw [show Finsupp.single i c = c • Finsupp.single i (1 : ℂ) from by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,Completion.coe_smul]
    exact W.smul_mem c (hw i)

theorem unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T S : P.Space →L[ℂ] E) (h : ∀ i, T (P.generator i) = S (P.generator i)) : T = S := by
  have he := P.total (T-S).ker (T-S).isClosed_ker fun i => by
    exact sub_eq_zero.mpr (h i)
  ext x
  exact sub_eq_zero.mp (show x ∈ (T-S).ker from he.symm ▸ Submodule.mem_top)

end
end Level23.Gram.Kernel
