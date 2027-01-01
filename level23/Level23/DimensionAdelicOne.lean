module
public import Level23.DimensionAdelic

/-! Any bounded function of adelic type one with holomorphic restriction is
proportional to the normalized adelic eta product. -/
@[expose] public section
open NumberField Topology Filter Matrix.GeneralLinearGroup UpperHalfPlane CongruenceSubgroup
open OMA.P_mo_398280_R1_H4
open scoped MatrixGroups ModularForm Manifold
namespace Level23.Adelic
noncomputable section

theorem slash_height (g : ℍ → ℂ) (γ : SL(2,ℤ)) (z : ℍ) :
    ‖(g ∣[(1:ℤ)] γ) z‖ * Real.sqrt z.im =
      ‖g (γ • z)‖ * Real.sqrt (γ • z).im := by
  rw [ModularForm.SL_slash_apply,zpow_neg_one,norm_mul,norm_inv,
      ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq,
      Real.sqrt_div z.im_pos.le,Real.sqrt_sq (norm_nonneg _)]
  ring

theorem slash_limit {g : ℍ → ℂ} {C : ℝ} (hb : ∀ z, ‖g z‖ * Real.sqrt z.im ≤ C)
    (γ : SL(2,ℤ)) : Tendsto (g ∣[(1:ℤ)] γ) atImInfty (𝓝 0) := by
  have ht : Tendsto (fun z : ℍ => Real.sqrt z.im) atImInfty atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_comap
  apply squeeze_zero_norm (fun z => ?_) ((tendsto_const_nhds (x := C)).div_atTop ht)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr z.im_pos),slash_height]
  exact hb _

theorem TypeOne.classical {f : G A → ℂ} (h : TypeOne f)
    (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (hh : MDiff (lowerForm f)) :
    Classical.WeightOne Classical.character (lowerForm f) := by
  refine ⟨?_,h.gamma⟩
  let g : CuspForm (Gamma1 23) 1 :=
    { toFun := lowerForm f
      slash_action_eq' := by
        rintro _ ⟨γ,hγ,rfl⟩
        funext z
        change ((lowerForm f) ∣[(1:ℤ)] γ) z = _
        rw [ModularForm.SL_slash_apply,zpow_neg_one,← div_eq_mul_inv,
          div_eq_iff (denom_ne_zero _ _),h.gamma γ (Gamma1_in_Gamma0 _ hγ),
          ((Gamma1_mem _ _).mp hγ).2.1,map_one,one_mul]
        simp [denom,mul_comm]
      holo' := hh
      zero_at_cusps' := by
        intro c hc
        have hle : Classical.G1 ≤ 𝒮ℒ := fun A ⟨γ, _, hγ⟩ ↦ ⟨γ,hγ⟩
        have hc' : IsCusp c 𝒮ℒ := hc.mono hle
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc']
        obtain ⟨C,hC⟩ := hb
        intro γ _
        apply slash_limit (C := C) (g := lowerForm f)
        intro z
        rw [lowerForm,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
          div_mul_cancel₀ _ (Real.sqrt_pos.mpr z.im_pos).ne']
        exact hC _ }
  exact ⟨g,rfl⟩

theorem TypeOne.proportional {f : G A → ℂ} (h : TypeOne f) {c : ℂ}
    (hc : lowerForm f = c • fFun) : f = c • lift := by
  have he (z : ℍ) : f (point z) = c * lift (point z) := by
    have H := congrFun hc z
    rw [lowerForm,Pi.smul_apply,smul_eq_mul,div_eq_iff (by
      exact_mod_cast (Real.sqrt_pos.mpr z.im_pos).ne')] at H
    rw [H,point,restriction]
    ring
  funext x
  obtain ⟨q,hq⟩ := decomposition x
  have H := h.left_reduce x q hq
  rw [he,mul_div_cancel_right₀ _ (everywhere_nonzero _),div_eq_iff (everywhere_nonzero x)] at H
  exact H

theorem TypeOne.unique {f : G A → ℂ} (h : TypeOne f)
    (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (hh : MDiff (lowerForm f)) :
    f = Classical.coeff (lowerForm f) 1 • lift :=
  h.proportional (Classical.weightOne_eq (h.classical hb hh))

theorem adelic_multiplicity_one :
    {f : G A → ℂ | TypeOne f ∧ (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ∧ MDiff (lowerForm f)}
      = (Submodule.span ℂ {lift} : Submodule ℂ (G A → ℂ)) := by
  ext f
  change _ ↔ f ∈ Submodule.span ℂ {lift}
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨h,hb,hh⟩
    exact ⟨_,(h.unique hb hh).symm⟩
  · rintro ⟨c,rfl⟩
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
    · intro q x; simp only [Pi.smul_apply,left]
    · intro x k h₁ h₂; simp only [Pi.smul_apply,right x k h₁ h₂]
    · intro u x; simp only [Pi.smul_apply,smul_eq_mul,central_action]; ring
    · intro x k hp hk; simp only [Pi.smul_apply,smul_eq_mul,rotation x k hp hk]; ring
    · obtain ⟨C,hC⟩ := bounded
      exact ⟨‖c‖*C,fun x => by
        rw [Pi.smul_apply,norm_smul]
        exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)⟩
    · have h : lowerForm (c • lift) = c • fFun := by
        rw [← lower_lift]
        funext z
        simp only [lowerForm,Pi.smul_apply,smul_eq_mul,mul_div_assoc]
      rw [h]
      have hF : MDiff fFun := Classical.cusp.holo'
      exact mdifferentiable_const.smul hF

end
end Level23.Adelic
