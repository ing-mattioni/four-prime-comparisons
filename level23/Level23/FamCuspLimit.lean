module
public import Level23.FamCuspRoute

/-! Period N and existence of a constant term at every cusp. -/
@[expose] public section
open CongruenceSubgroup Matrix OMA.Mo131814 UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Topology Manifold
namespace Level23.Artin.CubicFamily.Cusp
noncomputable section

variable {N : ℕ} {f : ℍ → ℂ}

theorem shift_eq (t : ℤ) : shift t = ModularGroup.T ^ t := by
  apply Subtype.ext
  exact (ModularGroup.coe_T_zpow t).symm

theorem sl_shift_limit (t : ℤ) {w : ℂ} (h : Tendsto f atImInfty (𝓝 w)) :
    Tendsto (f ∣[(1:ℤ)] shift t) atImInfty (𝓝 w) := by
  rw [shift_eq]
  exact (h.comp (tendsto_vadd_inf (t : ℝ))).congr
    (fun z ↦ (slash_T_iterate f 1 t z).symm)

theorem shift_inv (hl : Law N f) (γ : SL(2,ℤ)) :
    ((f ∣[(1:ℤ)] γ) ∣[(1:ℤ)] shift N) = (f ∣[(1:ℤ)] γ) := by
  let δ := γ * shift N * γ⁻¹
  have he : δ ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    rw [show δ 1 0 = -(N:ℤ) * γ 1 0 ^ 2 by
      unfold δ
      rw [lower_left]
      change ((γ : MatZ) * (shift N : MatZ)) 1 0 * γ 1 1 -
        ((γ : MatZ) * (shift N : MatZ)) 1 1 * γ 1 0 = _
      simp [shift,mkSL,Matrix.mul_apply,Fin.sum_univ_two]
      ring]
    simp
  have hχ : jacobiSym (δ 0 0) N = 1 := by
    rw [symbol_eq _ he]
    refine Eq.trans ?_ (jacobiSym.one_left N)
    apply jacobiSym.mod_left'
    rw [← ZMod.intCast_eq_intCast_iff']
    have hv : δ 1 1 = 1 + (N:ℤ) * γ 1 0 * γ 0 0 := by
      unfold δ
      rw [lower_right]
      change ((γ : MatZ) * (shift N : MatZ)) 1 1 * γ 0 0 -
        ((γ : MatZ) * (shift N : MatZ)) 1 0 * γ 0 1 = _
      simp [shift,mkSL,Matrix.mul_apply,Fin.sum_univ_two]
      linear_combination det γ
    simp [hv]
  rw [← SlashAction.slash_mul, show γ * shift N = δ * γ by simp [δ],
    SlashAction.slash_mul,hl δ he,hχ,Int.cast_one,one_smul]

theorem period (hl : Law N f) (γ : SL(2,ℤ)) :
    Function.Periodic ((f ∣[(1:ℤ)] γ) ∘ ofComplex) (N:ℝ) := by
  apply periodic_comp_ofComplex
  intro z
  have h := congrFun (shift_inv hl γ) z
  rwa [shift_eq,slash_T_iterate,Int.cast_natCast] at h

theorem has_limit (hN : 0 < N) (hl : Law N f) (hf : MDiff f)
    (γ : SL(2,ℤ)) (hb : IsBoundedAtImInfty (f ∣[(1:ℤ)] γ)) :
    ∃ w : ℂ, Tendsto (f ∣[(1:ℤ)] γ) atImInfty (𝓝 w) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hd : MDiff (f ∣[(1:ℤ)] γ) := hf.slash 1 (γ : GL (Fin 2) ℝ)
  have ha := analyticAt_cuspFunction_zero hn (period hl γ) hd hb
  refine ⟨_,(ha.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hn)).congr ?_⟩
  intro z
  exact eq_cuspFunction z hn.ne' (period hl γ)

/-- Within its Γ₁(N)-orbit each cusp admits a representative whose
lower-left entry is even. This avoids any dependence on cusp enumeration. -/
theorem even_representative (hN : Odd N) (hl : Law N f) (γ : SL(2,ℤ)) :
    ∃ γ' : SL(2,ℤ), Even (γ' 1 0) ∧ (f ∣[(1:ℤ)] γ') = (f ∣[(1:ℤ)] γ) := by
  rcases Int.even_or_odd (γ 1 0) with h|h
  · exact ⟨γ,h,rfl⟩
  let δ := mkSL 1 (1 - γ 0 0) N (1+N*(1-γ 0 0)) (by ring)
  have he : δ ∈ Gamma0 N := Gamma0_mem.mpr (by change ((N:ℤ) : ZMod N) = 0; simp)
  have hχ : jacobiSym (δ 0 0) N = 1 := jacobiSym.one_left N
  refine ⟨δ * γ,?_,by rw [SlashAction.slash_mul,hl δ he,hχ,Int.cast_one,one_smul]⟩
  apply ZMod.intCast_eq_zero_iff_even.mp
  change (((δ : MatZ) * (γ : MatZ)) 1 0 : ZMod 2) = 0
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  change (((N:ℤ)*γ 0 0 + (1+N*(1-γ 0 0))*γ 1 0 : ℤ) : ZMod 2) = 0
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,hN.natCast_zmod_two,
    Int.cast_sub,Int.cast_one,h.intCast_zmod_two]
  generalize ((γ 0 0 : ℤ) : ZMod 2) = x
  revert x
  decide

end
end Level23.Artin.CubicFamily.Cusp
