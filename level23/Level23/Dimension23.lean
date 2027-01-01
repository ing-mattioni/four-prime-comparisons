module
public import Level23.Newform

/-! The character eigenspace at weight one and level 23. Multiplication by
the eta product lands in weight two with first coefficient zero, so the
two-coefficient bound in the base project gives a single line. -/
@[expose] public section
open UpperHalfPlane CongruenceSubgroup OMA.P_mo_398280_R1_H4 OMA.Mo131814 OMA.S_mo_131814
open scoped MatrixGroups ModularForm Topology Manifold
namespace Level23.Classical
noncomputable section

abbrev G1 : Subgroup (GL (Fin 2) ℝ) := Gamma1 23

theorem period_one : (1 : ℝ) ∈ G1.strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem
    (show ModularGroup.T ∈ Gamma1 23 by
      rw [Gamma1_mem]
      decide)]
  exact AddSubgroup.mem_zmultiples _

def coeff (g : ℍ → ℂ) (n : ℕ) := (qExpansion 1 g).coeff n

theorem slash_of_weightOne {g : ℍ → ℂ} (h : WeightOne character g)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 23) :
    g ∣[(1:ℤ)] γ = chi23 (γ 0 0) • g := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hdet := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at hdet
  have hd := congrArg (fun x : ℤ ↦ (x : ZMod 23)) hdet
  push_cast at hd
  rw [Gamma0_mem.mp hγ, mul_zero, sub_zero] at hd
  have hc : character (γ 1 1) = chi23 (γ 0 0) := by
    change chi23 _ = _
    rw [← inv_eq_of_mul_eq_one_right hd, chi23_inv]
  funext z
  rw [ModularForm.SL_slash_apply, zpow_neg_one, ← div_eq_mul_inv,
    div_eq_iff (denom_ne_zero _ _), Pi.smul_apply, smul_eq_mul,h.2 γ hγ,hc]
  simp [denom,mul_right_comm]

theorem multiplied {g : ℍ → ℂ} (hg : WeightOne character g) :
    ∃ F : S23, ⇑F = fFun * g ∧ ∀ n, fourierCoeff F n = conv b (coeff g) n := by
  obtain ⟨f,rfl⟩ := hg.1
  let F : S23 := productForm f (slash_of_weightOne hg) f.holo'
    (fun γ => ⟨0,CuspFormClass.zero_at_infty_slash f γ⟩)
  let : Fact (IsCusp OnePoint.infty G1) :=
    ⟨G1.isCusp_of_mem_strictPeriods one_pos period_one⟩
  refine ⟨F,rfl,fun n => ?_⟩
  symm
  exact ModularFormClass.qExpansion_coeff_unique one_pos period23 (f := F)
    (fun z => series_product (b_series z) (d := coeff f)
      (ModularForm.hasSum_qExpansion f one_pos period_one z)) n

theorem weightOne_eq {g : ℍ → ℂ} (hg : WeightOne character g) :
    g = coeff g 1 • fFun := by
  have h0 : coeff g 0 = 0 := by
    obtain ⟨f,rfl⟩ := hg.1
    exact CuspFormClass.qExpansion_coeff_zero f one_pos period_one
  obtain ⟨F,hF,hc⟩ := multiplied hg
  have he : F = coeff g 1 • square := by
    apply coeff_ext
    · rw [hc,coeff_smul,square_coeff,(initial _).1,(initial b).1,b_zero,mul_zero,h0]
    · rw [hc,coeff_smul,square_coeff,(initial _).2,(initial b).2,
        b_zero,b_one,h0,sub_zero,sub_zero,mul_one]
  funext z
  have hz : fFun z ≠ 0 := by
    intro h
    apply etaProduct_ne_zero z
    unfold etaProduct
    rw [← theta_eta,h,zero_pow (by decide : 2 ≠ 0)]
  apply mul_left_cancel₀ hz
  have he' : (F : ℍ → ℂ) = coeff g 1 • (square : ℍ → ℂ) :=
    congrArg (fun s : S23 => (s : ℍ → ℂ)) he
  rw [hF,coe_square] at he'
  have := congrFun he' z
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul] at this ⊢
  rw [this,mul_left_comm]

/-- The subspace of weight-one cusp forms on Γ₁(23) with the indicated
transformation law on Γ₀(23). -/
def characterSpace : Submodule ℂ (CuspForm (Gamma1 23) 1) where
  carrier := {g | WeightOne character g}
  zero_mem' := by
    refine ⟨⟨0,rfl⟩,fun γ _ z => ?_⟩
    simp
  add_mem' {f g} hf hg := by
    refine ⟨⟨f+g,rfl⟩,fun γ hγ z => ?_⟩
    change f (γ • z) + g (γ • z) = _ * (f z + g z)
    rw [hf.2 γ hγ,hg.2 γ hγ,← mul_add]
  smul_mem' a g hg := by
    refine ⟨⟨a • g,rfl⟩,fun γ hγ z => ?_⟩
    change a * g (γ • z) = _ * (a * g z)
    rw [hg.2 γ hγ,mul_left_comm]

theorem characterSpace_eq :
    characterSpace = Submodule.span ℂ {cusp} := by
  apply le_antisymm
  · intro g hg
    apply Submodule.mem_span_singleton.mpr
    refine ⟨coeff g 1,?_⟩
    exact DFunLike.coe_injective (weightOne_eq hg).symm
  · apply Submodule.span_le.mpr
    rintro g (rfl : g = cusp)
    exact weightOne

theorem dimension_one : Module.finrank ℂ characterSpace = 1 := by
  rw [characterSpace_eq]
  exact finrank_span_singleton (fun h => nonzero
    (congrArg (fun g : CuspForm (Gamma1 23) 1 => (g : ℍ → ℂ)) h))

theorem normalized_unique {g : ℍ → ℂ} (hg : WeightOne character g)
    (h1 : coeff g 1 = 1) : g = fFun := by
  simpa only [h1,one_smul] using weightOne_eq hg

end
end Level23.Classical
