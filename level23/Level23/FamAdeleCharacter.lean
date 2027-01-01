module
public import Level23.FamAdeleCenter

@[expose] public section
open NumberField Topology Filter Matrix.GeneralLinearGroup UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups
namespace Level23.Adelic.LevelN
noncomputable section

variable {N : ℕ} {f : Form N} {χ : DirichletCharacter ℂ N}

theorem real_twist (hχ : HasCharacter f χ) (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 N) (g : G ℝ) (hg : 0 < g.det.val) :
    realValue f (modReal γ * g) = χ (γ 1 1) * realValue f g := by
  have hf : f (modReal γ • (g • I)) =
      χ (γ 1 1) * denom (modReal γ) ↑(g • I) * f (g • I) := by
    simpa [denom,modReal] using! hχ γ hγ (g • I)
  unfold realValue
  rw [map_mul,mod_det,one_mul,mul_smul,hf,denom_cocycle_σ,σ,ite_eq_left hg,
      ContinuousAlgEquiv.refl_apply]
  have h := denom_ne_zero (modReal γ) (g • I)
  have h' := denom_ne_zero g I
  field_simp

theorem real_scalar (f : Form N) (g : G ℝ) (hg : 0 < g.det.val) (r : ℝˣ) :
    realValue f (g * scalar2 r) =
      ((|r.val| : ℝ) / (r.val : ℂ)) * realValue f g := by
  have hs : scalar2 r • I = I := by
    ext1
    rw [coe_smul_of_det_pos (det_s_pos _)]
    simp [num,denom,scalar2, mul_comm]
  have hd : denom (scalar2 r) I = (r.val : ℂ) := by simp [denom,scalar2]
  rw [realValue,realValue,map_mul,Units.val_mul,det_s,Real.sqrt_mul hg.le,
      Real.sqrt_sq_eq_abs,Complex.ofReal_mul,mul_smul,hs,denom_cocycle_σ,σ,
      ite_eq_left (det_s_pos _),ContinuousAlgEquiv.refl_apply,hs,hd]
  ring

variable [NeZero N]

theorem scalar_lift (hχ : HasCharacter f χ) (u : Aˣ) (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 N)
    (hk : qFinite (modRat γ) * scalar2 (finiteUnit u) ∈ K1 N)
    (x : G A) : lift f (x * scalar2 u) =
    (χ (γ 1 1) * ((|(realUnit u).val| : ℝ) / ((realUnit u).val : ℂ))) * lift f x := by
  obtain ⟨q,hq⟩ := decomposition N x
  have he : qReal (modRat γ * q) * arch (x * scalar2 u) =
      modReal γ * (qReal q * arch x * scalar2 (realUnit u)) := by
    rw [map_mul qReal,qReal_modRat,map_mul arch]
    rw [show arch (scalar2 u) = scalar2 (realUnit u) from
      Matrix.GeneralLinearGroup.map_scalar _ _]
    simp only [mul_assoc]
  have hp : 0 < (qReal q * arch x * scalar2 (realUnit u)).det.val := by
    rw [map_mul,Units.val_mul]
    exact mul_pos hq.2 (det_s_pos _)
  have hc : Good N (x * scalar2 u) (modRat γ * q) := by
    constructor
    · rw [map_mul qFinite,map_mul finitePart,show finitePart (scalar2 u) = scalar2 (finiteUnit u)
          from Matrix.GeneralLinearGroup.map_scalar _ _,← mul_assoc,mul_assoc _ (qFinite q),
          mul_assoc _ (qFinite q * finitePart x),← scalar_commute (finiteUnit u) (qFinite q * finitePart x), ← mul_assoc]
      exact (K1 N).mul_mem hk hq.1
    · rw [he,map_mul,mod_det,one_mul]
      exact hp
  rw [lift_eq f hc,he,real_twist hχ _ hγ _ hp,real_scalar f _ hq.2,lift_eq f hq,mul_assoc]

theorem scalar_principal (f : Form N) (r : ℚˣ) (x : G A) : lift f (x * scalar2 (principalUnit r)) = lift f x := by
  rw [scalar2,← scalar_commute,
    show scalar (Fin 2) (principalUnit r) = diagonal (scalar2 r) from
      (Matrix.GeneralLinearGroup.map_scalar (n := Fin 2) (algebraMap ℚ A) r).symm,left]

/-- No prescribed base point is required to have nonzero value. -/
theorem exists_point (hf : f ≠ 0) : ∃ x, lift f x ≠ 0 := by
  by_contra! h
  exact nonzero f hf (funext h)

def point (hf : f ≠ 0) : G A := (exists_point hf).choose

theorem point_ne (hf : f ≠ 0) : lift f (point hf) ≠ 0 := (exists_point hf).choose_spec

def centralValue (hf : f ≠ 0) (u : Aˣ) : ℂ :=
  lift f (point hf * scalar2 u) / lift f (point hf)

theorem scalar_formula (hf : f ≠ 0) (hχ : HasCharacter f χ) (u : Aˣ) (x : G A) :
    lift f (x * scalar2 u) = centralValue hf u * lift f x := by
  obtain ⟨r, hr, h⟩ := balance (finiteUnit u)
  let r' := Units.mk0 r hr.ne'
  let u' := principalUnit r' * u
  obtain ⟨γ,hγ, hk, _⟩ := correct_scalar N (finiteUnit u') h
  let t := (realUnit u').val
  let c := χ (γ 1 1) * ((|t| : ℝ) / (t : ℂ))
  have H (y : G A) : lift f (y * scalar2 u) = c * lift f y := by
    have H' := scalar_lift hχ u' γ hγ hk y
    rw [show scalar2 u' = scalar2 (principalUnit r') * scalar2 u from map_mul _ _ _,
       scalar_commute (principalUnit r'), ← mul_assoc, scalar_principal] at H'
    exact H'
  rw [centralValue,H,H,mul_div_cancel_right₀ _ (point_ne hf)]

def central (hf : f ≠ 0) (hχ : HasCharacter f χ) : Aˣ →* ℂ where
  toFun := centralValue hf
  map_one' := by rw [centralValue,map_one,mul_one,div_self (point_ne hf)]
  map_mul' u v := by
    rw [centralValue,map_mul,← mul_assoc,scalar_formula hf hχ v,mul_div_assoc,mul_comm]
    rfl

theorem central_action (hf : f ≠ 0) (hχ : HasCharacter f χ) (u : Aˣ) (x : G A) :
    lift f (x * scalar2 u) = central hf hχ u * lift f x :=
  scalar_formula hf hχ u x

theorem central_continuous (hf : f ≠ 0) (hχ : HasCharacter f χ) : Continuous (central hf hχ) := by
  have hs : Continuous (scalar2 : Aˣ → G A) := by
    apply Units.continuous_iff.mpr
    constructor
    · exact (continuous_pi (fun _ : Fin 2 => (show Continuous (fun u : Aˣ => u.val) from Units.continuous_val))).matrix_diagonal
    · exact (continuous_pi (fun _ : Fin 2 => (show Continuous (fun u : Aˣ => u.inv) from Units.continuous_coe_inv))).matrix_diagonal
  exact ((lift_continuous f).comp ((continuous_const (y := point hf)).mul hs)).div_const _

theorem central_principal (hf : f ≠ 0) (hχ : HasCharacter f χ) (r : ℚˣ) :
    central hf hχ (principalUnit r) = 1 := by
  change centralValue hf _ = _
  rw [centralValue,scalar_principal,div_self (point_ne hf)]

theorem central_explicit (hf : f ≠ 0) (hχ : HasCharacter f χ)
    (u : Aˣ) (hu : ∀ w, ‖pv w (finiteUnit u).val‖ = 1)
    (d : ℤ) (hd : deep N ((d : F) * (finiteUnit u).val - 1)) :
    central hf hχ u = χ d *
      ((|(realUnit u).val| : ℝ) / ((realUnit u).val : ℂ)) := by
  obtain ⟨γ,hγ,hk,he⟩ := correct_scalar N (finiteUnit u) hu
  have hi := (integral_iff ((finiteUnit u)⁻¹).val).mpr fun w => by rw [pv_inv,norm_inv,hu,inv_one]
  have h := deep_mul (deep_add he (deep_neg hd)) hi
  rw [← sub_eq_add_neg,sub_sub_sub_cancel_right,← sub_mul,mul_assoc,
    ← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one,← Int.cast_sub,deep_int,Int.cast_sub,
    sub_eq_zero] at h
  have ht := scalar_lift hχ u γ hγ hk (point hf)
  rw [h] at ht
  change centralValue hf _ = _
  rw [centralValue,ht,mul_div_cancel_right₀ _ (point_ne hf)]

end
end Level23.Adelic.LevelN
