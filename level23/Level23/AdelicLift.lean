module
public import Level23.Newform
public import Level23.AdelicLevel

@[expose] public section
open NumberField IsDedekindDomain UpperHalfPlane CongruenceSubgroup OMA.P_mo_398280_R1_H4
open scoped MatrixGroups NumberField.AdeleRing
namespace Level23.Adelic
noncomputable section


abbrev infinity := (default : InfinitePlace ℚ)

def archRing : A →+* ℝ :=
  (InfinitePlace.Completion.ringEquivRealOfIsReal
    (IsTotallyReal.isReal infinity)).toRingHom.comp
    ((Pi.evalRingHom _ infinity).comp (RingHom.fst _ _))

abbrev finiteRing : A →+* F := RingHom.snd _ _
abbrev diagonal : G ℚ →* G A := glMap (algebraMap ℚ A)
abbrev arch : G A →* G ℝ := glMap archRing
abbrev finitePart : G A →* G F := glMap finiteRing

theorem arch_diag (q : G ℚ) : arch (diagonal q) = qReal q := by
  ext i j
  change (archRing.comp (algebraMap ℚ A)) (q i j) = (q i j : ℝ)
  rw [Subsingleton.elim (archRing.comp (algebraMap ℚ A)) (algebraMap ℚ ℝ)]
  rfl

theorem finite_diag (q : G ℚ) : finitePart (diagonal q) = qFinite q := rfl

def realValue (g : G ℝ) : ℂ :=
  (Real.sqrt g.det.val : ℂ) * fFun (g • I) / denom g I

theorem mod_det (γ : SL(2, ℤ)) : (modReal γ).det = 1 :=
  Matrix.SpecialLinearGroup.coeToGL_det _

theorem realValue_left (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 23)
    (g : G ℝ) (hg : 0 < g.det.val) : realValue (modReal γ * g) = realValue g := by
  have hf : fFun (modReal γ • (g • I)) =
      denom (modReal γ) ↑(g • I) * fFun (g • I) := by
    have H := Classical.transform γ (Gamma1_in_Gamma0 _ hγ) (g • I)
    rw [((Gamma1_mem _ _).mp hγ).2.1, map_one, one_mul] at H
    simpa [denom, modReal] using! H
  unfold realValue
  rw [map_mul,mod_det,one_mul,mul_smul,hf,denom_cocycle_σ,σ,ite_eq_left hg,
      ContinuousAlgEquiv.refl_apply]
  have h := denom_ne_zero (modReal γ) (g • I)
  have h' := denom_ne_zero g I
  field_simp

theorem realValue_from_z (z : ℍ) :
    realValue (z.toSL2R : G ℝ) = Real.sqrt z.im * fFun z := by
  have h : (z.toSL2R : G ℝ) • I = z := z.toSL2R_smul_I
  have hdet : (z.toSL2R : G ℝ).det = 1 := Matrix.SpecialLinearGroup.coeToGL_det _
  have hd : denom (z.toSL2R : G ℝ) I = 1 / Real.sqrt z.im := by
    simp [denom]
  rw [realValue,hdet,h,hd]
  simp [mul_comm]

/-- A rational left reduction with positive real component and finite component in K₁(23). -/
def Good (x : G A) (q : G ℚ) : Prop :=
  qFinite q * finitePart x ∈ K1 ∧ 0 < (qReal q * arch x).det.val

theorem independent {x : G A} {q r : G ℚ} (hq : Good x q) (hr : Good x r) :
    realValue (qReal q * arch x) = realValue (qReal r * arch x) := by
  have hf : qFinite (q * r⁻¹) ∈ K1 := by
    have H := K1.mul_mem hq.1 (K1.inv_mem hr.1)
    simpa only [map_mul,map_inv,mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using H
  have he : qReal (q * r⁻¹) * (qReal r * arch x) = qReal q * arch x := by
    simp [mul_assoc]
  have hp : 0 < (qReal (q * r⁻¹)).det.val := by
    have H := hq.2
    rw [← he, map_mul, Units.val_mul] at H
    exact pos_of_mul_pos_left H hr.2.le
  obtain ⟨γ,hγ,eq⟩ := intersect _ hp hf
  rw [← he, ← eq, qReal_modRat, realValue_left γ hγ _ hr.2]

open scoped _root_.Classical in
def lift (x : G A) : ℂ :=
  if h : ∃ q, Good x q then realValue (qReal h.choose * arch x) else 0

theorem lift_eq {x : G A} {q : G ℚ} (h : Good x q) :
    lift x = realValue (qReal q * arch x) := by
  have e : ∃ q, Good x q := ⟨_,h⟩
  rw [lift, dite_eq_left e]
  exact independent e.choose_spec h

theorem lift_base {x : G A} (hk : finitePart x ∈ K1) (hp : 0 < (arch x).det.val) :
    lift x = realValue (arch x) := by
  have h : Good x 1 := by simpa only [Good, map_one, one_mul] using And.intro hk hp
  rw [lift_eq h, map_one, one_mul]

theorem left (r : G ℚ) (x : G A) : lift (diagonal r * x) = lift x := by
  by_cases h : ∃ q, Good (diagonal r * x) q
  · obtain ⟨q,hq⟩ := h
    have hr : Good x (q * r) := by
      simpa only [Good,map_mul,finite_diag,arch_diag,mul_assoc] using hq
    rw [lift_eq hq, lift_eq hr]
    simp only [map_mul,arch_diag,mul_assoc]
  · have h' : ¬∃ r, Good x r := by
      rintro ⟨q,hq⟩
      exact h ⟨q * r⁻¹, by simpa [Good,arch_diag,finite_diag,mul_assoc] using hq⟩
    simp [lift,h,h']

theorem right (x k : G A) (ha : arch k = 1) (hk : finitePart k ∈ K1) :
    lift (x * k) = lift x := by
  have he (q : G ℚ) : Good (x * k) q ↔ Good x q := by
    simp only [Good, map_mul, ha, mul_one, ← mul_assoc]
    exact and_congr_left' (K1.mul_mem_cancel_right hk)
  by_cases h : ∃ q, Good x q
  · obtain ⟨q,hq⟩ := h
    rw [lift_eq ((he q).mpr hq), lift_eq hq, map_mul, ha, mul_one]
  · have h' : ¬∃ q, Good (x * k) q := by simpa only [he] using h
    simp [lift,h,h']

def realInverse : ℝ →+* InfiniteAdeleRing ℚ :=
  RingHom.pi fun v => (InfinitePlace.Completion.ringEquivRealOfIsReal
    (IsTotallyReal.isReal v)).symm.toRingHom

def paired (a : G ℝ) (b : G F) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j => (realInverse (a i j), b i j)

theorem paired_mul (a c : G ℝ) (b d : G F) :
    paired a b * paired c d = paired (a * c) (b * d) := by
  ext i j
  apply Prod.ext
  · change (RingHom.fst _ _).mapMatrix (paired a b * paired c d) i j =
      realInverse ((a * c) i j)
    rw [map_mul]
    change (realInverse.mapMatrix a.val * realInverse.mapMatrix c.val) i j =
      realInverse.mapMatrix (a.val * c.val) i j
    rw [map_mul]
  · change finiteRing.mapMatrix (paired a b * paired c d) i j = (b * d) i j
    rw [map_mul]; rfl

theorem paired_one : paired 1 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [paired, Matrix.one_apply, h] <;> rfl

def join (a : G ℝ) (b : G F) : G A where
  val := paired a b
  inv := paired a⁻¹ b⁻¹
  val_inv := by rw [paired_mul,mul_inv_cancel,mul_inv_cancel,paired_one]
  inv_val := by rw [paired_mul,inv_mul_cancel,inv_mul_cancel,paired_one]

@[simp] theorem arch_join (a : G ℝ) (b : G F) : arch (join a b) = a := by
  ext i j
  exact (InfinitePlace.Completion.ringEquivRealOfIsReal
    (IsTotallyReal.isReal infinity)).apply_symm_apply _

@[simp] theorem finite_join (a : G ℝ) (b : G F) : finitePart (join a b) = b := by
  ext i j
  rfl

theorem restriction (z : ℍ) :
    lift (join (z.toSL2R : G ℝ) 1) = Real.sqrt z.im * fFun z := by
  rw [lift_base,arch_join,realValue_from_z]
  · simp
  · rw [arch_join,Matrix.SpecialLinearGroup.coeToGL_det]; simp

theorem nonzero : lift ≠ 0 := by
  intro h
  apply Classical.nonzero
  ext z
  have he := restriction z
  rw [h,Pi.zero_apply] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast (Real.sqrt_pos.mpr z.im_pos).ne')

end
end Level23.Adelic
