module
public import Level23.AdelicStrong
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section
open NumberField IsDedekindDomain Topology Filter UpperHalfPlane CongruenceSubgroup
open OMA.P_mo_398280_R1_H4 OMA.Mo131814 OMA.S_mo_131814
open scoped MatrixGroups
namespace Level23.Adelic
noncomputable section

theorem finite_cont : Continuous finitePart := by
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_matrix fun i j => continuous_snd.comp (Units.continuous_val.matrix_elem i j)
  · exact continuous_matrix fun i j => continuous_snd.comp (Units.continuous_coe_inv.matrix_elem i j)

theorem arch_cont : Continuous arch := by
  have H : Continuous archRing :=
    InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
      (IsTotallyReal.isReal infinity) |>.continuous.comp
      ((continuous_apply infinity).comp continuous_fst)
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_matrix fun i j => H.comp (Units.continuous_val.matrix_elem i j)
  · exact continuous_matrix fun i j => H.comp (Units.continuous_coe_inv.matrix_elem i j)

theorem real_cont : Continuous realValue := by
  have hf : Continuous fFun := Classical.cusp.holo'.continuous
  have hd : Continuous (fun x : G ℝ => x.det.val) := Units.continuous_val.matrix_det
  have he : Continuous (fun x : G ℝ => denom x I) := by unfold denom; fun_prop
  exact ((Complex.continuous_ofReal.comp hd.sqrt).mul
    (hf.comp (continuous_id.smul continuous_const))).div he (fun x => denom_ne_zero x I)

theorem good_open (q : G ℚ) : IsOpen {x | Good x q} := by
  have hf := (continuous_const (y := qFinite q)).mul finite_cont
  have ha := (continuous_const (y := qReal q)).mul arch_cont
  have hd : Continuous (fun x : G ℝ => x.det.val) := Units.continuous_val.matrix_det
  exact (K1_open.preimage hf).inter (isOpen_lt continuous_const (hd.comp ha))

theorem lift_continuous : Continuous lift := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨q,hq⟩ := decomposition x
  have ht := real_cont.comp ((continuous_const (y := qReal q)).mul arch_cont)
  exact ht.continuousAt.congr (Filter.eventuallyEq_of_mem ((good_open q).mem_nhds hq)
    (fun _ h => (lift_eq h).symm))

scoped instance : T2Space F := inferInstanceAs (T2Space (RestrictedProduct
  (fun v : Place => v.adicCompletion ℚ) (fun v => (v.adicCompletionIntegers ℚ : Set _)) cofinite))

theorem integers_compact : IsCompact (integers : Set F) := by
  let R (v : Place) := v.adicCompletion ℚ
  let B (v : Place) : Set (R v) := v.adicCompletionIntegers ℚ
  have hc (v : Place) : CompactSpace (B v) := by
    let _ : Fact (prime v).Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
    let e := (pad v).toHomeomorph
    have H : B v = e ⁻¹' Metric.closedBall 0 1 := by
      ext x
      have hb := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v
      rw [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right]
      refine ⟨fun h => hb.1 h,fun h => ?_⟩
      obtain ⟨y,hy,he⟩ := hb.2.2 (show e x ∈ PadicInt.subring (prime v) from h)
      exact (pad v).injective he ▸ hy
    rw [← isCompact_iff_compactSpace,H]
    exact e.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have h : IsCompact (Set.range (RestrictedProduct.structureMap R B cofinite)) :=
    isCompact_range RestrictedProduct.isEmbedding_structureMap.continuous
  rw [RestrictedProduct.range_structureMap] at h
  exact h

theorem level_compact : IsCompact (K1 : Set (G F)) := by
  let S : Set (Matrix (Fin 2) (Fin 2) F) := (integers : Set F).matrix
  have hs : IsCompact S := integers_compact.matrix
  have hv : IsCompact (MulOpposite.op '' S) := hs.image MulOpposite.opHomeomorph.continuous
  have h := Units.isClosedEmbedding_embedProduct.isCompact_preimage (hs.prod hv)
  exact h.of_isClosed_subset (OpenSubgroup.isClosed (⟨K1,K1_open⟩ : OpenSubgroup (G F)))
    fun _ h => ⟨h.1.1,_,h.2.1,rfl⟩

/-- The holomorphic weight-one type on the real stabilizer of i. -/
theorem rotation (x : G A) (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
    lift (x * join k 1) = ((Real.sqrt k.det.val : ℂ) / denom k I) * lift x := by
  obtain ⟨q,hq⟩ := decomposition x
  have H : Good (x * join k 1) q := by
    refine ⟨by simpa only [map_mul,finite_join,mul_one] using hq.1, ?_⟩
    rw [map_mul arch,arch_join,← mul_assoc,map_mul,Units.val_mul]
    exact mul_pos hq.2 hp
  rw [lift_eq H, lift_eq hq, map_mul arch,arch_join,← mul_assoc,realValue,realValue,
    map_mul,Units.val_mul,Real.sqrt_mul hq.2.le,Complex.ofReal_mul,mul_smul,hk,
    denom_cocycle_σ,σ,ite_eq_left hp,ContinuousAlgEquiv.refl_apply,hk]
  ring

theorem everywhere_nonzero (x : G A) : lift x ≠ 0 := by
  obtain ⟨q,hq⟩ := decomposition x
  rw [lift_eq hq, realValue]
  refine div_ne_zero (mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hq.2).ne') ?_)
    (denom_ne_zero _ _)
  intro h
  apply etaProduct_ne_zero ((qReal q * arch x) • I)
  unfold etaProduct
  rw [← theta_eta,h,zero_pow (by decide : 2 ≠ 0)]

end
end Level23.Adelic
