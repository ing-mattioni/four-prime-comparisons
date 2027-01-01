module
public import Level23.AdelicTopology
public import Mathlib.NumberTheory.ModularForms.Bounds

@[expose] public section
open NumberField Topology Filter Matrix.GeneralLinearGroup UpperHalfPlane CongruenceSubgroup
open OMA.P_mo_398280_R1_H4
open scoped MatrixGroups
namespace Level23.Adelic
noncomputable section

theorem norm_real (g : G ℝ) (hg : 0 < g.det.val) :
    ‖realValue g‖ = Real.sqrt (g • I).im * ‖fFun (g • I)‖ := by
  rw [realValue,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    im_smul_eq_div_normSq,abs_of_pos hg,show I.im = 1 by simp,mul_one,Complex.normSq_eq_norm_sq,
    Real.sqrt_div hg.le, Real.sqrt_sq (norm_nonneg _)]
  ring

theorem bounded : ∃ C : ℝ, ∀ x : G A, ‖lift x‖ ≤ C := by
  obtain ⟨C,h⟩ := CuspFormClass.exists_bound Classical.cusp
  refine ⟨C, fun x => ?_⟩
  obtain ⟨q,hq⟩ := decomposition x
  rw [lift_eq hq,norm_real _ hq.2,mul_comm]
  have H := h ((qReal q * arch x) • I)
  rw [Int.cast_one, ← Real.sqrt_eq_rpow] at H
  exact (le_div_iff₀ (Real.sqrt_pos.mpr (UpperHalfPlane.im_pos _))).mp H

theorem finite_residue {x : F} (hx : x ∈ integers) : ∃ a : ℤ, deep (x - a) := by
  obtain ⟨q,hq⟩ := approx (qf (23 : ℚ)⁻¹ * x)
  obtain ⟨y,hy,he⟩ := (deep_iff (x - qf (23*q))).mpr (by
    rw [mul_sub,← map_mul,← mul_assoc,inv_mul_cancel₀ (by norm_num : (23:ℚ) ≠ 0),one_mul]
    exact hq)
  have h : qf (23*q) ∈ integers := by
    rw [show qf (23*q) = x - 23*y from (sub_eq_iff_comm.mp he).symm]
    exact integers.sub_mem hx (integers.mul_mem (by norm_num) hy)
  obtain ⟨a,ha⟩ := (integral_rat _).mp h
  rw [← ha,map_intCast] at he
  exact ⟨a,y,hy,he⟩

theorem deep_neg {x : F} (hx : deep x) : deep (-x) := by
  obtain ⟨a,ha,he⟩ := hx
  exact ⟨-a,integers.neg_mem ha, by rw [he,mul_neg]⟩

theorem residue_product {x y : F} {a d : ℤ} (hy : y ∈ integers)
    (hx : deep (x - a)) (hd : deep (y - d)) (h : x*y = 1) :
    (23 : ℤ) ∣ a*d - 1 := by
  have he := deep_add (deep_mul hx hy) (deep_mul hd (intCast_mem integers a))
  rw [show (x - a) * y + (y - d) * a = -(↑(a*d - 1 : ℤ) : F) by
        push_cast; linear_combination h] at he
  have he' := deep_neg he
  rw [neg_neg,deep_int,ZMod.intCast_zmod_eq_zero_iff_dvd] at he'
  exact he'

abbrev scalar2 {R : Type} [CommRing R] : Rˣ →* G R := scalar (Fin 2)

/-- A finite unit is corrected by a matrix with the required lower right residue. -/
theorem correct_scalar (v : Fˣ) (hu : ∀ w, ‖pv w v.val‖ = 1) :
    ∃ γ ∈ Gamma0 23, qFinite (modRat γ) * scalar2 v ∈ K1 ∧
      deep ((γ 1 1 : F) * v.val - 1) := by
  have hv := (integral_iff v.val).mpr fun w => (hu w).le
  have hi := (integral_iff (v⁻¹).val).mpr fun w => by rw [pv_inv,norm_inv,hu,inv_one]
  obtain ⟨a,ha⟩ := finite_residue hv
  obtain ⟨d,hd⟩ := finite_residue hi
  obtain ⟨b,hb⟩ := residue_product hi ha hd v.val_inv
  let m := !![a,b;(23:ℤ),d]
  have hm : m.det = 1 := by simp [m,Matrix.det_fin_two]; linear_combination hb
  let γ : SL(2,ℤ) := ⟨m,hm⟩
  have hγ : γ ∈ Gamma0 23 := Gamma0_mem.mpr (by change ((23 : ℤ) : ZMod 23) = 0; decide)
  have he : deep ((d : F) * v.val - 1) := by
    have H := deep_neg (deep_mul hd hv)
    rw [sub_mul,← Units.val_mul,inv_mul_cancel,Units.val_one,neg_sub] at H
    exact H
  have hf : deep ((a : F) * (v⁻¹).val - 1) := by
    have H := deep_neg (deep_mul ha hi)
    rw [sub_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,neg_sub] at H
    exact H
  have mul (g : SL(2,ℤ)) (w : Fˣ) (i j) :
      (qFinite (modRat g) * scalar2 w) i j = (g i j : F) * w.val := by
    rw [Units.val_mul, scalar2, coe_scalar]
    change ((qFinite (modRat g)).val * Matrix.diagonal (fun _ : Fin 2 => w.val)) i j = _
    rw [Matrix.mul_diagonal]
    change qf ((g i j : ℤ) : ℚ) * w.val = _
    rw [map_intCast]
  refine ⟨γ,hγ,⟨?_,?_⟩,he⟩
  · simp only [cond, mul]
    exact ⟨fun _ _ => integers.mul_mem (intCast_mem _ _) hv,
      deep_mul ((deep_int _).mpr (Gamma0_mem.mp hγ)) hv,he⟩
  · rw [mul_inv_rev, ← map_inv, ← map_inv, ← map_inv, scalar2, scalar_commute]
    change cond (qFinite (modRat γ⁻¹) * scalar2 v⁻¹)
    simp only [cond,mul]
    refine ⟨fun _ _ => integers.mul_mem (intCast_mem _ _) hi,
      deep_mul ((deep_int _).mpr (Gamma0_mem.mp ((Gamma0 _).inv_mem hγ))) hi,?_⟩
    have he' : (γ⁻¹) 1 1 = a := by
      rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]; rfl
    rw [he']; exact hf

theorem real_twist (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 23) (g : G ℝ) (hg : 0 < g.det.val) :
    realValue (modReal γ * g) = Classical.character (γ 1 1) * realValue g := by
  have hf : fFun (modReal γ • (g • I)) =
      Classical.character (γ 1 1) * denom (modReal γ) ↑(g • I) * fFun (g • I) := by
    simpa [denom,modReal] using! Classical.transform γ hγ (g • I)
  unfold realValue
  rw [map_mul,mod_det,one_mul,mul_smul,hf,denom_cocycle_σ,σ,ite_eq_left hg,
      ContinuousAlgEquiv.refl_apply]
  have h := denom_ne_zero (modReal γ) (g • I)
  have h' := denom_ne_zero g I
  field_simp

theorem twist_sq (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 23) :
    (Classical.character (γ 1 1))^2 = 1 := by
  have h := chi_sq γ⁻¹ ((Gamma0 _).inv_mem hγ)
  change chi23 (γ 1 1 : ZMod 23) ^ 2 = 1
  have he : (γ⁻¹) 0 0 = γ 1 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]; rfl
  rw [he] at h
  rw [sq]; exact h

theorem det_s (r : ℝˣ) : (scalar2 r).det.val = r.val^2 := by
  simp [scalar2,sq]

theorem det_s_pos (r : ℝˣ) : 0 < (scalar2 r).det.val := by
  rw [det_s]; exact sq_pos_of_ne_zero r.ne_zero

theorem real_scalar (g : G ℝ) (hg : 0 < g.det.val) (r : ℝˣ) :
    realValue (g * scalar2 r) =
      ((|r.val| : ℝ) / (r.val : ℂ)) * realValue g := by
  have hs : scalar2 r • I = I := by
    ext1
    rw [coe_smul_of_det_pos (det_s_pos _)]
    simp [num,denom,scalar2, mul_comm]
  have hd : denom (scalar2 r) I = (r.val : ℂ) := by simp [denom,scalar2]
  rw [realValue,realValue,map_mul,Units.val_mul,det_s,Real.sqrt_mul hg.le,
      Real.sqrt_sq_eq_abs,Complex.ofReal_mul,mul_smul,hs,denom_cocycle_σ,σ,
      ite_eq_left (det_s_pos _),ContinuousAlgEquiv.refl_apply,hs,hd]
  ring

abbrev realUnit : Aˣ →* ℝˣ := Units.map archRing
abbrev finiteUnit : Aˣ →* Fˣ := Units.map finiteRing

theorem scalar_lift (u : Aˣ) (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 23)
    (hk : qFinite (modRat γ) * scalar2 (finiteUnit u) ∈ K1)
    (x : G A) : lift (x * scalar2 u) =
    (Classical.character (γ 1 1) * ((|(realUnit u).val| : ℝ) / ((realUnit u).val : ℂ))) * lift x := by
  obtain ⟨q,hq⟩ := decomposition x
  have he : qReal (modRat γ * q) * arch (x * scalar2 u) =
      modReal γ * (qReal q * arch x * scalar2 (realUnit u)) := by
    rw [map_mul qReal,qReal_modRat,map_mul arch]
    rw [show arch (scalar2 u) = scalar2 (realUnit u) from
      Matrix.GeneralLinearGroup.map_scalar _ _]
    simp only [mul_assoc]
  have hp : 0 < (qReal q * arch x * scalar2 (realUnit u)).det.val := by
    rw [map_mul,Units.val_mul]
    exact mul_pos hq.2 (det_s_pos _)
  have hc : Good (x * scalar2 u) (modRat γ * q) := by
    constructor
    · rw [map_mul qFinite,map_mul finitePart,show finitePart (scalar2 u) = scalar2 (finiteUnit u)
          from Matrix.GeneralLinearGroup.map_scalar _ _,← mul_assoc,mul_assoc _ (qFinite q),
          mul_assoc _ (qFinite q * finitePart x),← scalar_commute (finiteUnit u) (qFinite q * finitePart x), ← mul_assoc]
      exact K1.mul_mem hk hq.1
    · rw [he,map_mul,mod_det,one_mul]
      exact hp
  rw [lift_eq hc,he,real_twist _ hγ _ hp,real_scalar _ hq.2,lift_eq hq,mul_assoc]

abbrev principalUnit : ℚˣ →* Aˣ := NumberField.IdeleGroup.unitEmbedding ℤ ℚ

theorem scalar_principal (r : ℚˣ) (x : G A) : lift (x * scalar2 (principalUnit r)) = lift x := by
  rw [scalar2,← scalar_commute,
    show scalar (Fin 2) (principalUnit r) = diagonal (scalar2 r) from
      (Matrix.GeneralLinearGroup.map_scalar (n := Fin 2) (algebraMap ℚ A) r).symm,left]

def centralValue (u : Aˣ) : ℂ := lift (scalar2 u) / lift 1

theorem scalar_formula (u : Aˣ) :
    (∀ x : G A, lift (x * scalar2 u) = centralValue u * lift x) ∧ (centralValue u)^2 = 1 := by
  obtain ⟨r, hr, h⟩ := balance (finiteUnit u)
  let r' := Units.mk0 r hr.ne'
  let u' := principalUnit r' * u
  obtain ⟨γ,hγ, hk, _⟩ := correct_scalar (finiteUnit u') h
  let t := (realUnit u').val
  let c := Classical.character (γ 1 1) * ((|t| : ℝ) / (t : ℂ))
  have H (x : G A) : lift (x * scalar2 u) = c * lift x := by
    have H' := scalar_lift u' γ hγ hk x
    rw [show scalar2 u' = scalar2 (principalUnit r') * scalar2 u from map_mul _ _ _,
       scalar_commute (principalUnit r'), ← mul_assoc, scalar_principal] at H'
    exact H'
  have HC : centralValue u = c := by
    rw [centralValue,← one_mul (scalar2 u),H,mul_div_cancel_right₀ _ (everywhere_nonzero 1)]
  rw [HC]
  refine ⟨H,?_⟩
  have ht : t ≠ 0 := (realUnit u').ne_zero
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  unfold c
  rw [mul_pow,twist_sq γ hγ,one_mul,div_pow, ← Complex.ofReal_pow,sq_abs,
    Complex.ofReal_pow,div_self (pow_ne_zero _ ht')]

def central : Aˣ →* ℂ where
  toFun := centralValue
  map_one' := by rw [centralValue, map_one,div_self (everywhere_nonzero _)]
  map_mul' u v := by
    rw [centralValue,map_mul,(scalar_formula v).1, mul_div_assoc,mul_comm]
    rfl

theorem central_action (u : Aˣ) (x : G A) :
    lift (x * scalar2 u) = central u * lift x := (scalar_formula u).1 x

theorem central_square (u : Aˣ) : central u ^ 2 = 1 := (scalar_formula u).2

theorem central_continuous : Continuous central := by
  have hs : Continuous (scalar2 : Aˣ → G A) := by
    apply Units.continuous_iff.mpr
    constructor
    · exact (continuous_pi (fun _ : Fin 2 => (show Continuous (fun u : Aˣ => u.val) from Units.continuous_val))).matrix_diagonal
    · exact (continuous_pi (fun _ : Fin 2 => (show Continuous (fun u : Aˣ => u.inv) from Units.continuous_coe_inv))).matrix_diagonal
  exact (lift_continuous.comp hs).div_const _

theorem central_principal (r : ℚˣ) : central (principalUnit r) = 1 := by
  change centralValue _ = _
  rw [centralValue,← one_mul (scalar2 (principalUnit r)),scalar_principal,
    div_self (everywhere_nonzero _)]

theorem central_explicit (u : Aˣ) (hu : ∀ w, ‖pv w (finiteUnit u).val‖ = 1)
    (d : ℤ) (hd : deep ((d : F) * (finiteUnit u).val - 1)) :
    central u = Classical.character d *
      ((|(realUnit u).val| : ℝ) / ((realUnit u).val : ℂ)) := by
  obtain ⟨γ,hγ,hk,he⟩ := correct_scalar (finiteUnit u) hu
  have hi := (integral_iff ((finiteUnit u)⁻¹).val).mpr fun w => by rw [pv_inv,norm_inv,hu,inv_one]
  have h := deep_mul (deep_add he (deep_neg hd)) hi
  rw [← sub_eq_add_neg,sub_sub_sub_cancel_right,← sub_mul,mul_assoc,
    ← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one,← Int.cast_sub,deep_int,Int.cast_sub,
    sub_eq_zero] at h
  have ht := scalar_lift u γ hγ hk 1
  rw [one_mul,h] at ht
  change centralValue u = _
  rw [centralValue,ht,mul_div_cancel_right₀ _ (everywhere_nonzero 1)]

end
end Level23.Adelic
