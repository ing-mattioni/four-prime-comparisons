module
public import Level23.AdelicUnits
public import Level23.AdelicLift
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped MatrixGroups
namespace Level23.Adelic
noncomputable section

variable {R : Type} [CommRing R]

def upper (x : R) : G R where
  val := !![1,x;0,1]
  inv := !![1,-x;0,1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

def lower (x : R) : G R where
  val := !![1,0;x,1]
  inv := !![1,0;-x,1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

def scale (a b : Rˣ) : G R where
  val := !![a.val,0;0,b.val]
  inv := !![a.inv,0;0,b.inv]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem det_upper (x : R) : (upper x).det = 1 := by
  ext; simp [upper,Matrix.det_fin_two]

@[simp] theorem det_lower (x : R) : (lower x).det = 1 := by
  ext; simp [lower,Matrix.det_fin_two]

@[simp] theorem det_scale (a b : Rˣ) : (scale a b).det = a * b := by
  ext; simp [scale,Matrix.det_fin_two]

theorem upper_cont : Continuous (upper : F → G F) := by
  apply Units.continuous_iff.mpr
  constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [upper] <;> fun_prop

theorem lower_cont : Continuous (lower : F → G F) := by
  apply Units.continuous_iff.mpr
  constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [lower] <;> fun_prop

def rationalSL : Subgroup (G F) :=
  Subgroup.map qFinite (Matrix.GeneralLinearGroup.det.ker : Subgroup (G ℚ))

def closedSL : Subgroup (G F) := rationalSL.topologicalClosure

theorem upper_mem (x : F) : upper x ∈ closedSL := by
  obtain ⟨q,h⟩ := rational_sequence x
  apply mem_closure_of_tendsto ((upper_cont.tendsto x).comp h)
  refine Eventually.of_forall fun n => ⟨upper (q n), det_upper _, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qFinite,glMap,upper,Matrix.GeneralLinearGroup.map_apply]

theorem lower_mem (x : F) : lower x ∈ closedSL := by
  obtain ⟨q,h⟩ := rational_sequence x
  apply mem_closure_of_tendsto ((lower_cont.tendsto x).comp h)
  refine Eventually.of_forall fun n => ⟨lower (q n), det_lower _, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qFinite,glMap,lower,Matrix.GeneralLinearGroup.map_apply]

theorem scale_mem (u : Fˣ) : scale u u⁻¹ ∈ closedSL := by
  have he : scale u u⁻¹ = upper u.val * lower (-u.inv) * upper u.val *
      (upper (-1) * lower 1 * upper (-1)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper,lower,scale,Matrix.mul_apply,Fin.sum_univ_two]
  rw [he]
  exact closedSL.mul_mem
    (closedSL.mul_mem (closedSL.mul_mem (upper_mem _) (lower_mem _)) (upper_mem _))
    (closedSL.mul_mem (closedSL.mul_mem (upper_mem _) (lower_mem _)) (upper_mem _))

theorem diagonalize (g : G F) (hg : g.det = 1) (ha : IsUnit (g 0 0)) : g ∈ closedSL := by
  obtain ⟨u,hu⟩ := ha
  have hd := congrArg Units.val hg
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,← hu,Units.val_one] at hd
  have he : g 1 1 = g 1 0 * u.inv * g 0 1 + u.inv := by
    apply u.isUnit.mul_left_cancel
    rw [mul_add]
    rw [show u.val * (g 1 0 * u.inv * g 0 1) = u.val * u.inv * (g 0 1 * g 1 0) by ring]
    rw [u.val_inv,one_mul]
    linear_combination hd
  have h : g = lower (g 1 0 * u.inv) * scale u u⁻¹ * upper (u.inv * g 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper, lower, scale, Matrix.mul_apply, Fin.sum_univ_two, ← hu,
        mul_assoc, he]
  exact h.symm ▸ closedSL.mul_mem (closedSL.mul_mem (lower_mem _) (scale_mem _)) (upper_mem _)

/-- Strong approximation for SL₂ via transvections and a simultaneous adelic pivot. -/
theorem strong (g : G F) (hg : g.det = 1) : g ∈ closedSL := by
  let t := selector (g 0 0) (g 1 0)
  have he : (g⁻¹) 0 0 * g 0 0 + (g⁻¹) 0 1 * g 1 0 = 1 := by
    have H := congrArg (fun m : G F => m 0 0) (inv_mul_cancel g)
    simpa only [Units.val_mul,Units.val_one,Matrix.one_apply_eq,Matrix.mul_apply,Fin.sum_univ_two] using H
  have hu : IsUnit ((upper t * g) 0 0) := by
    rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]
    change IsUnit (1 * g 0 0 + t * g 1 0)
    rw [one_mul]
    exact pivot_unit _ _ _ _ he
  exact (closedSL.mul_mem_cancel_left (upper_mem t)).mp
    (diagonalize _ (by rw [map_mul,det_upper,hg,one_mul]) hu)

theorem deep_iff (x : F) : deep x ↔ qf (23 : ℚ)⁻¹ * x ∈ integers := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    have H : qf (23 : ℚ)⁻¹ * 23 = 1 := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg qf (by norm_num : (23 : ℚ)⁻¹ * 23 = 1)
    rw [← mul_assoc,H,one_mul]; exact hy
  · intro h
    refine ⟨_,h,?_⟩
    have H : (23 : F) * qf (23 : ℚ)⁻¹ = 1 := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg qf (by norm_num : (23 : ℚ) * 23⁻¹ = 1)
    rw [← mul_assoc,H,one_mul]

theorem cond_open : IsOpen {g : G F | cond g} := by
  have H (i j : Fin 2) : Continuous (fun g : G F => g i j) :=
    Units.continuous_val.matrix_elem i j
  simp only [cond, deep_iff, Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    integer_open.preimage (H i j)).inter ?_
  exact (integer_open.preimage (continuous_const.mul (H 1 0))).inter
    (integer_open.preimage (continuous_const.mul ((H 1 1).sub continuous_const)))

theorem K1_open : IsOpen (K1 : Set (G F)) :=
  cond_open.inter (cond_open.preimage continuous_inv)

theorem K1_diag (u : Fˣ) (hu : ∀ v, ‖pv v u.val‖ = 1) : scale u 1 ∈ K1 := by
  have h (u : Fˣ) (hu : ∀ v, ‖pv v u.val‖ = 1) : cond (scale u 1) := by
    refine ⟨fun i j => ?_, by simpa [scale] using deep_zero, by simpa [scale] using deep_zero⟩
    have hi := (integral_iff u.val).mpr fun v => (hu v).le
    fin_cases i <;> fin_cases j <;> simp [scale,hi]
  refine ⟨h u hu, ?_⟩
  have he : (scale u 1)⁻¹ = scale u⁻¹ 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [scale]
  rw [he]
  exact h u⁻¹ fun v => by rw [pv_inv,norm_inv,hu,inv_one]

theorem reduce_unit (g : G F) (hu : ∀ v, ‖pv v g.det.val‖ = 1) :
    ∃ q : G ℚ, q.det = 1 ∧ qFinite q * g ∈ K1 := by
  let y := scale g.det 1 * g⁻¹
  have he : y ∈ closedSL := strong _ (by simp [y])
  have op : IsOpen {m : G F | m * g ∈ K1} :=
    K1_open.preimage (continuous_id.mul continuous_const)
  have hy : y ∈ {m : G F | m * g ∈ K1} := by
    change scale g.det 1 * g⁻¹ * g ∈ K1
    rw [inv_mul_cancel_right]
    exact K1_diag _ hu
  change y ∈ closure (rationalSL : Set (G F)) at he
  obtain ⟨_,hg,q,hq,rfl⟩ := mem_closure_iff.mp he _ op hy
  exact ⟨q,hq,hg⟩

theorem scalar_reduction (x : G A) :
    ∃ q : G ℚ, (∀ v, ‖pv v (qFinite q * finitePart x).det.val‖ = 1) ∧
      0 < (qReal q * arch x).det.val := by
  obtain ⟨r,hr,hf⟩ := balance (finitePart x).det
  have h : (arch x).det.val ≠ 0 := (arch x).det.ne_zero
  let s := if 0 < (arch x).det.val then r else -r
  have hs : s ≠ 0 := by unfold s; split <;> simp [hr.ne']
  let u := Units.mk0 s hs
  refine ⟨scale u 1, fun v => ?_, ?_⟩
  · rw [map_mul,Units.val_mul,qFinite,glMap,Matrix.GeneralLinearGroup.map_det,
      det_scale,mul_one]
    change ‖pv v (qf s * (finitePart x).det.val)‖ = 1
    unfold s
    split
    · exact hf v
    · rw [map_neg,neg_mul,map_neg,norm_neg]
      exact hf v
  · rw [map_mul,Units.val_mul,det_qReal,det_scale,mul_one]
    change 0 < (s : ℝ) * (arch x).det.val
    unfold s
    split
    · exact mul_pos (by positivity) (by assumption)
    · exact mul_pos_of_neg_of_neg (by push_cast; exact neg_neg_of_pos (by positivity)) (by grind)

/-- The finite right level and the positive real component form a cover
of the quotient for the left rational action. -/
theorem decomposition (x : G A) : ∃ q : G ℚ, Good x q := by
  obtain ⟨r,hr,hp⟩ := scalar_reduction x
  obtain ⟨q,hq,hk⟩ := reduce_unit _ hr
  refine ⟨q*r, ?_, ?_⟩
  · rwa [map_mul,mul_assoc]
  · rw [map_mul qReal,mul_assoc,map_mul,Units.val_mul,det_qReal,hq,Units.val_one,
      Rat.cast_one,one_mul]
    exact hp

end
end Level23.Adelic
