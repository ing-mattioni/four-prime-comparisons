module
public import Level23.AdelicCenter
public import Level23.FamAdeleTopology

@[expose] public section
open NumberField Topology Filter Matrix.GeneralLinearGroup UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups
namespace Level23.Adelic.LevelN
noncomputable section

variable {N : ℕ} (f : Form N) (χ : DirichletCharacter ℂ N)

/-- The nebentypus transformation in weight one. -/
def HasCharacter : Prop :=
  ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * (γ 1 0 * (z : ℂ) + γ 1 1) * f z

theorem norm_real (g : G ℝ) (hg : 0 < g.det.val) :
    ‖realValue f g‖ = Real.sqrt (g • I).im * ‖f (g • I)‖ := by
  rw [realValue,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    im_smul_eq_div_normSq,abs_of_pos hg,show I.im = 1 by simp,mul_one,Complex.normSq_eq_norm_sq,
    Real.sqrt_div hg.le, Real.sqrt_sq (norm_nonneg _)]
  ring

variable [NeZero N]

theorem bounded : ∃ C : ℝ, ∀ x : G A, ‖lift f x‖ ≤ C := by
  obtain ⟨C,h⟩ := CuspFormClass.exists_bound f
  refine ⟨C, fun x => ?_⟩
  obtain ⟨q,hq⟩ := decomposition N x
  rw [lift_eq f hq,norm_real f _ hq.2,mul_comm]
  have H := h ((qReal q * arch x) • I)
  rw [Int.cast_one, ← Real.sqrt_eq_rpow] at H
  exact (le_div_iff₀ (Real.sqrt_pos.mpr (UpperHalfPlane.im_pos _))).mp H

theorem finite_residue (N : ℕ) [NeZero N] {x : F} (hx : x ∈ integers) : ∃ a : ℤ, deep N (x - a) := by
  obtain ⟨q,hq⟩ := approx (qf (N : ℚ)⁻¹ * x)
  obtain ⟨y,hy,he⟩ := (deep_iff N (x - qf (N*q))).mpr (by
    rw [mul_sub,← map_mul,← mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N:ℚ) ≠ 0),one_mul]
    exact hq)
  have h : qf (N*q) ∈ integers := by
    rw [show qf (N*q) = x - N*y from (sub_eq_iff_comm.mp he).symm]
    exact integers.sub_mem hx (integers.mul_mem (natCast_mem _ _) hy)
  obtain ⟨a,ha⟩ := (integral_rat _).mp h
  rw [← ha,map_intCast] at he
  exact ⟨a,y,hy,he⟩

omit [NeZero N] in
theorem deep_neg {x : F} (hx : deep N x) : deep N (-x) := by
  obtain ⟨a,ha,he⟩ := hx
  exact ⟨-a,integers.neg_mem ha, by rw [he,mul_neg]⟩

theorem residue_product {x y : F} {a d : ℤ} (hy : y ∈ integers)
    (hx : deep N (x - a)) (hd : deep N (y - d)) (h : x*y = 1) :
    (N : ℤ) ∣ a*d - 1 := by
  have he := deep_add (deep_mul hx hy) (deep_mul hd (intCast_mem integers a))
  rw [show (x - a) * y + (y - d) * a = -(↑(a*d - 1 : ℤ) : F) by
        push_cast; linear_combination h] at he
  have he' := deep_neg he
  rw [neg_neg,deep_int,ZMod.intCast_zmod_eq_zero_iff_dvd] at he'
  exact he'

/-- A finite unit is corrected by a matrix with the required lower right residue. -/
theorem correct_scalar (N : ℕ) [NeZero N] (v : Fˣ) (hu : ∀ w, ‖pv w v.val‖ = 1) :
    ∃ γ ∈ Gamma0 N, qFinite (modRat γ) * scalar2 v ∈ K1 N ∧
      deep N ((γ 1 1 : F) * v.val - 1) := by
  have hv := (integral_iff v.val).mpr fun w => (hu w).le
  have hi := (integral_iff (v⁻¹).val).mpr fun w => by rw [pv_inv,norm_inv,hu,inv_one]
  obtain ⟨a,ha⟩ := finite_residue N hv
  obtain ⟨d,hd⟩ := finite_residue N hi
  obtain ⟨b,hb⟩ := residue_product hi ha hd v.val_inv
  let m := !![a,b;(N:ℤ),d]
  have hm : m.det = 1 := by simp [m,Matrix.det_fin_two]; linear_combination hb
  let γ : SL(2,ℤ) := ⟨m,hm⟩
  have hγ : γ ∈ Gamma0 N := Gamma0_mem.mpr (by change ((N : ℤ) : ZMod N) = 0; simp)
  have he : deep N ((d : F) * v.val - 1) := by
    have H := deep_neg (deep_mul hd hv)
    rw [sub_mul,← Units.val_mul,inv_mul_cancel,Units.val_one,neg_sub] at H
    exact H
  have hf : deep N ((a : F) * (v⁻¹).val - 1) := by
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
    change cond N (qFinite (modRat γ⁻¹) * scalar2 v⁻¹)
    simp only [cond,mul]
    refine ⟨fun _ _ => integers.mul_mem (intCast_mem _ _) hi,
      deep_mul ((deep_int _).mpr (Gamma0_mem.mp ((Gamma0 _).inv_mem hγ))) hi,?_⟩
    have he' : (γ⁻¹) 1 1 = a := by
      rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]; rfl
    rw [he']; exact hf

end
end Level23.Adelic.LevelN
