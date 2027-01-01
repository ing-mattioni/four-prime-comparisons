module
public import Level23.AdelicTopology
public import Level23.FamAdeleStrong

@[expose] public section
open NumberField IsDedekindDomain Topology Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

namespace Level23.Adelic.LevelN
noncomputable section

variable {N : ℕ} (f : Form N)

theorem real_cont : Continuous (realValue f) := by
  have hf : Continuous f := f.holo'.continuous
  have hd : Continuous (fun x : G ℝ => x.det.val) := Units.continuous_val.matrix_det
  have he : Continuous (fun x : G ℝ => denom x I) := by unfold denom; fun_prop
  exact ((Complex.continuous_ofReal.comp hd.sqrt).mul
    (hf.comp (continuous_id.smul continuous_const))).div he (fun x => denom_ne_zero x I)

variable [NeZero N]

theorem good_open (q : G ℚ) : IsOpen {x | Good N x q} := by
  have hf := (continuous_const (y := qFinite q)).mul finite_cont
  have ha := (continuous_const (y := qReal q)).mul arch_cont
  have hd : Continuous (fun x : G ℝ => x.det.val) := Units.continuous_val.matrix_det
  exact ((K1_open N).preimage hf).inter (isOpen_lt continuous_const (hd.comp ha))

theorem lift_continuous : Continuous (lift f) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨q,hq⟩ := decomposition N x
  have ht := (real_cont f).comp ((continuous_const (y := qReal q)).mul arch_cont)
  exact ht.continuousAt.congr (Filter.eventuallyEq_of_mem ((good_open (N := N) q).mem_nhds hq)
    (fun _ h => (lift_eq f h).symm))

theorem level_compact (N : ℕ) [NeZero N] : IsCompact (K1 N : Set (G F)) := by
  let S : Set (Matrix (Fin 2) (Fin 2) F) := (integers : Set F).matrix
  have hs : IsCompact S := integers_compact.matrix
  have hv : IsCompact (MulOpposite.op '' S) := hs.image MulOpposite.opHomeomorph.continuous
  have h := Units.isClosedEmbedding_embedProduct.isCompact_preimage (hs.prod hv)
  exact h.of_isClosed_subset (OpenSubgroup.isClosed (⟨K1 N,K1_open N⟩ : OpenSubgroup (G F)))
    fun _ h => ⟨h.1.1,_,h.2.1,rfl⟩

/-- The holomorphic weight-one type on the real stabilizer of i. -/
theorem rotation (x : G A) (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
    lift f (x * join k 1) = ((Real.sqrt k.det.val : ℂ) / denom k I) * lift f x := by
  obtain ⟨q,hq⟩ := decomposition N x
  have H : Good N (x * join k 1) q := by
    refine ⟨by simpa only [map_mul,finite_join,mul_one] using hq.1, ?_⟩
    rw [map_mul arch,arch_join,← mul_assoc,map_mul,Units.val_mul]
    exact mul_pos hq.2 hp
  rw [lift_eq f H, lift_eq f hq, map_mul arch,arch_join,← mul_assoc,realValue,realValue,
    map_mul,Units.val_mul,Real.sqrt_mul hq.2.le,Complex.ofReal_mul,mul_smul,hk,
    denom_cocycle_σ,σ,ite_eq_left hp,ContinuousAlgEquiv.refl_apply,hk]
  ring

end
end Level23.Adelic.LevelN
