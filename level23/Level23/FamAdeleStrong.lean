module
public import Level23.AdelicStrong
public import Level23.FamAdeleLift

@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped MatrixGroups

namespace Level23.Adelic.LevelN
noncomputable section

variable (N : ℕ) [NeZero N]

theorem deep_iff (x : F) : deep N x ↔ qf (N : ℚ)⁻¹ * x ∈ integers := by
  have hn : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  constructor
  · rintro ⟨y,hy,rfl⟩
    have H : qf (N : ℚ)⁻¹ * N = 1 := by
      simpa only [map_mul,map_natCast,map_one] using congrArg qf (inv_mul_cancel₀ hn)
    rw [← mul_assoc,H,one_mul]; exact hy
  · intro h
    refine ⟨_,h,?_⟩
    have H : (N : F) * qf (N : ℚ)⁻¹ = 1 := by
      simpa only [map_mul,map_natCast,map_one] using congrArg qf (mul_inv_cancel₀ hn)
    rw [← mul_assoc,H,one_mul]

theorem cond_open : IsOpen {g : G F | cond N g} := by
  have H (i j : Fin 2) : Continuous (fun g : G F => g i j) :=
    Units.continuous_val.matrix_elem i j
  simp only [cond, deep_iff, Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    integer_open.preimage (H i j)).inter ?_
  exact (integer_open.preimage (continuous_const.mul (H 1 0))).inter
    (integer_open.preimage (continuous_const.mul ((H 1 1).sub continuous_const)))

theorem K1_open : IsOpen (K1 N : Set (G F)) :=
  (cond_open N).inter ((cond_open N).preimage continuous_inv)

omit [NeZero N] in
theorem K1_diag (u : Fˣ) (hu : ∀ v, ‖pv v u.val‖ = 1) : scale u 1 ∈ K1 N := by
  have h (u : Fˣ) (hu : ∀ v, ‖pv v u.val‖ = 1) : cond N (scale u 1) := by
    refine ⟨fun i j => ?_, by simpa [scale] using deep_zero N, by simpa [scale] using deep_zero N⟩
    have hi := (integral_iff u.val).mpr fun v => (hu v).le
    fin_cases i <;> fin_cases j <;> simp [scale,hi]
  refine ⟨h u hu, ?_⟩
  have he : (scale u 1)⁻¹ = scale u⁻¹ 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [scale]
  rw [he]
  exact h u⁻¹ fun v => by rw [pv_inv,norm_inv,hu,inv_one]

theorem reduce_unit (g : G F) (hu : ∀ v, ‖pv v g.det.val‖ = 1) :
    ∃ q : G ℚ, q.det = 1 ∧ qFinite q * g ∈ K1 N := by
  let y := scale g.det 1 * g⁻¹
  have he : y ∈ closedSL := strong _ (by simp [y])
  have op : IsOpen {m : G F | m * g ∈ K1 N} :=
    (K1_open N).preimage (continuous_id.mul continuous_const)
  have hy : y ∈ {m : G F | m * g ∈ K1 N} := by
    change scale g.det 1 * g⁻¹ * g ∈ K1 N
    rw [inv_mul_cancel_right]
    exact K1_diag N _ hu
  change y ∈ closure (rationalSL : Set (G F)) at he
  obtain ⟨_,hg,q,hq,rfl⟩ := mem_closure_iff.mp he _ op hy
  exact ⟨q,hq,hg⟩

/-- The finite right level and the positive real component form a cover
of the quotient for the left rational action. -/
theorem decomposition (x : G A) : ∃ q : G ℚ, Good N x q := by
  obtain ⟨r,hr,hp⟩ := scalar_reduction x
  obtain ⟨q,hq,hk⟩ := reduce_unit N _ hr
  refine ⟨q*r, ?_, ?_⟩
  · rwa [map_mul,mul_assoc]
  · rw [map_mul qReal,mul_assoc,map_mul,Units.val_mul,det_qReal,hq,Units.val_one,
      Rat.cast_one,one_mul]
    exact hp

end
end Level23.Adelic.LevelN
