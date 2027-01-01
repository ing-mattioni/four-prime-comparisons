module
public import Level23.AdelicLift
public import Level23.FamAdeleLevel

@[expose] public section
open NumberField IsDedekindDomain UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups NumberField.AdeleRing

namespace Level23.Adelic.LevelN
noncomputable section

abbrev Form (N : ℕ) := CuspForm ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 1

variable {N : ℕ} (f : Form N)

def realValue (g : G ℝ) : ℂ :=
  (Real.sqrt g.det.val : ℂ) * f (g • I) / denom g I

theorem realValue_left (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 N)
    (g : G ℝ) (hg : 0 < g.det.val) : realValue f (modReal γ * g) = realValue f g := by
  have hf : f (modReal γ • (g • I)) =
      denom (modReal γ) ↑(g • I) * f (g • I) := by
    have h : modReal γ ∈ (Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) := ⟨γ,hγ,rfl⟩
    simpa only [zpow_one] using SlashInvariantForm.slash_action_eqn'' f h (g • I)
  unfold realValue
  rw [map_mul,mod_det,one_mul,mul_smul,hf,denom_cocycle_σ,σ,ite_eq_left hg,
      ContinuousAlgEquiv.refl_apply]
  have h := denom_ne_zero (modReal γ) (g • I)
  have h' := denom_ne_zero g I
  field_simp

theorem realValue_from_z (z : ℍ) :
    realValue f (z.toSL2R : G ℝ) = Real.sqrt z.im * f z := by
  have h : (z.toSL2R : G ℝ) • I = z := z.toSL2R_smul_I
  have hdet : (z.toSL2R : G ℝ).det = 1 := Matrix.SpecialLinearGroup.coeToGL_det _
  have hd : denom (z.toSL2R : G ℝ) I = 1 / Real.sqrt z.im := by
    simp [denom]
  rw [realValue,hdet,h,hd]
  simp [mul_comm]

/-- A rational left reduction with positive real component and finite component in K₁(N). -/
def Good (N : ℕ) (x : G A) (q : G ℚ) : Prop :=
  qFinite q * finitePart x ∈ K1 N ∧ 0 < (qReal q * arch x).det.val

variable [NeZero N]

theorem independent {x : G A} {q r : G ℚ} (hq : Good N x q) (hr : Good N x r) :
    realValue f (qReal q * arch x) = realValue f (qReal r * arch x) := by
  have hf : qFinite (q * r⁻¹) ∈ K1 N := by
    have H := (K1 N).mul_mem hq.1 ((K1 N).inv_mem hr.1)
    simpa only [map_mul,map_inv,mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using H
  have he : qReal (q * r⁻¹) * (qReal r * arch x) = qReal q * arch x := by
    simp [mul_assoc]
  have hp : 0 < (qReal (q * r⁻¹)).det.val := by
    have H := hq.2
    rw [← he, map_mul, Units.val_mul] at H
    exact pos_of_mul_pos_left H hr.2.le
  obtain ⟨γ,hγ,eq⟩ := intersect _ hp hf
  rw [← he, ← eq, qReal_modRat, realValue_left f γ hγ _ hr.2]

open scoped _root_.Classical in
def lift (x : G A) : ℂ :=
  if h : ∃ q, Good N x q then realValue f (qReal h.choose * arch x) else 0

theorem lift_eq {x : G A} {q : G ℚ} (h : Good N x q) :
    lift f x = realValue f (qReal q * arch x) := by
  have e : ∃ q, Good N x q := ⟨_,h⟩
  rw [lift, dite_eq_left e]
  exact independent f e.choose_spec h

theorem lift_base {x : G A} (hk : finitePart x ∈ K1 N) (hp : 0 < (arch x).det.val) :
    lift f x = realValue f (arch x) := by
  have h : Good N x 1 := by simpa only [Good, map_one, one_mul] using And.intro hk hp
  rw [lift_eq f h, map_one, one_mul]

theorem left (r : G ℚ) (x : G A) : lift f (diagonal r * x) = lift f x := by
  by_cases h : ∃ q, Good N (diagonal r * x) q
  · obtain ⟨q,hq⟩ := h
    have hr : Good N x (q * r) := by
      simpa only [Good,map_mul,finite_diag,arch_diag,mul_assoc] using hq
    rw [lift_eq f hq, lift_eq f hr]
    simp only [map_mul,arch_diag,mul_assoc]
  · have h' : ¬∃ r, Good N x r := by
      rintro ⟨q,hq⟩
      exact h ⟨q * r⁻¹, by simpa [Good,arch_diag,finite_diag,mul_assoc] using hq⟩
    simp [lift,h,h']

theorem right (x k : G A) (ha : arch k = 1) (hk : finitePart k ∈ K1 N) :
    lift f (x * k) = lift f x := by
  have he (q : G ℚ) : Good N (x * k) q ↔ Good N x q := by
    simp only [Good, map_mul, ha, mul_one, ← mul_assoc]
    exact and_congr_left' ((K1 N).mul_mem_cancel_right hk)
  by_cases h : ∃ q, Good N x q
  · obtain ⟨q,hq⟩ := h
    rw [lift_eq f ((he q).mpr hq), lift_eq f hq, map_mul, ha, mul_one]
  · have h' : ¬∃ q, Good N (x * k) q := by simpa only [he] using h
    simp [lift,h,h']

theorem restriction (z : ℍ) :
    lift f (join (z.toSL2R : G ℝ) 1) = Real.sqrt z.im * f z := by
  rw [lift_base,arch_join,realValue_from_z]
  · simp
  · rw [arch_join,Matrix.SpecialLinearGroup.coeToGL_det]; simp

theorem injective (N : ℕ) [NeZero N] : Function.Injective (lift (N := N)) := by
  intro f g h
  ext z
  have he := restriction f z
  rw [h,restriction] at he
  exact mul_left_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr z.im_pos).ne') he.symm

theorem nonzero (hf : f ≠ 0) : lift f ≠ 0 := by
  intro h
  apply hf
  ext z
  have he := restriction f z
  rw [h,Pi.zero_apply] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast (Real.sqrt_pos.mpr z.im_pos).ne')

end
end Level23.Adelic.LevelN
