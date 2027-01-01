module
public import Level23.LocalHaar
public import Level23.PlaceIwahori

/-! Integrating continuous functions over the full maximal compact subgroup. -/
@[expose] public section
open NumberField MeasureTheory MeasureTheory.Measure Topology Filter
open scoped Classical ENNReal ComplexConjugate
namespace Level23.Adelic.Principal
open Orbit
noncomputable section

local instance instPrimePSM (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable (v : Place)

private theorem boundedProd {g h : G (localRing v)}
    (hg : ∀ i j, ‖g i j‖ ≤ 1) (hh : ∀ i j, ‖h i j‖ ≤ 1) (i j : Fin 2) :
    ‖(g*h) i j‖ ≤ 1 := by
  rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
  all_goals
    rw [norm_mul]
    exact (mul_le_mul (hg _ _) (hh _ _) (norm_nonneg _) zero_le_one).trans (by simp)

def ints : Subgroup (G (localRing v)) where
  carrier := {g | integralP v g}
  one_mem' := by simp [integralP]
  mul_mem' {g h} hg hh := by
    change integralP v g at hg
    change integralP v h at hh
    exact ⟨boundedProd v hg.1 hh.1,by rw [mul_inv_rev]; exact boundedProd v hh.2 hg.2⟩
  inv_mem' {g} hg := by
    change integralP v g at hg
    exact ⟨hg.2,by rw [inv_inv]; exact hg.1⟩

theorem level_le_ints : levelP v ≤ ints v := by
  intro g hg
  rw [levelP_iff] at hg
  exact ⟨hg.1.1,hg.2.1⟩

theorem ints_open : IsOpen (ints v : Set (G (localRing v))) :=
  (ints v).isOpen_of_mem_nhds (Filter.mem_of_superset ((levelP_open v).mem_nhds
    (levelP v).one_mem) (level_le_ints v))

theorem ints_compact : IsCompact (ints v : Set (G (localRing v))) := by
  let S : Set (Matrix (Fin 2) (Fin 2) (localRing v)) := (Metric.closedBall 0 1).matrix
  have hs : IsCompact S := (isCompact_closedBall _ _).matrix
  have hv : IsCompact (MulOpposite.op '' S) := hs.image MulOpposite.opHomeomorph.continuous
  have h := Units.isClosedEmbedding_embedProduct.isCompact_preimage (hs.prod hv)
  apply h.of_isClosed_subset (OpenSubgroup.isClosed (⟨ints v,ints_open v⟩ :
    OpenSubgroup (G (localRing v))))
  intro g hg
  change integralP v g at hg
  refine ⟨?_,(g⁻¹).val,?_,rfl⟩
  · intro i j
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hg.1 i j
  · intro i j
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hg.2 i j

def posK : TopologicalSpace.PositiveCompacts (G (localRing v)) :=
  ⟨⟨ints v,ints_compact v⟩,1,mem_interior_iff_mem_nhds.mpr
    ((ints_open v).mem_nhds (ints v).one_mem)⟩

def haarK : Measure (G (localRing v)) := Measure.haarMeasure (posK v)
instance haarK_haar : (haarK v).IsHaarMeasure := by unfold haarK; infer_instance

theorem massK : haarK v (ints v) = 1 :=
  Measure.haarMeasure_self (K₀ := posK v)

def avgK (f : G (localRing v) → ℂ) : ℂ :=
  ∫ k in (ints v : Set (G (localRing v))), f k ∂haarK v

theorem avg_add (f h : G (localRing v) → ℂ) (hf : Continuous f) (hh : Continuous h) :
    avgK v (fun k => f k + h k) = avgK v f + avgK v h :=
  integral_add (hf.continuousOn.integrableOn_compact (ints_compact v))
    (hh.continuousOn.integrableOn_compact (ints_compact v))

theorem avg_smul (c : ℂ) (f : G (localRing v) → ℂ) :
    avgK v (fun k => c * f k) = c * avgK v f := integral_const_mul _ _

theorem avg_conj (f : G (localRing v) → ℂ) :
    avgK v (fun k => conj (f k)) = conj (avgK v f) := integral_conj

theorem avg_one : avgK v (fun _ => 1) = 1 := by
  simp [avgK,Measure.real,massK]

theorem avg_normSq (f : G (localRing v) → ℂ) :
    avgK v (fun k => conj (f k) * f k) =
      ((∫ k in (ints v : Set (G (localRing v))), Complex.normSq (f k) ∂haarK v) : ℝ) := by
  simp only [avgK,← Complex.normSq_eq_conj_mul_self,integral_complex_ofReal]

theorem avg_nonneg (f : G (localRing v) → ℂ) (_hf : Continuous f) :
    0 ≤ (avgK v (fun k => conj (f k) * f k)).re := by
  rw [avg_normSq,Complex.ofReal_re]
  exact integral_nonneg fun _ => Complex.normSq_nonneg _

theorem avg_pos (f : G (localRing v) → ℂ) (hf : Continuous f) (k : G (localRing v))
    (hk : integralP v k) (h : f k ≠ 0) : 0 < (avgK v (fun k => conj (f k) * f k)).re := by
  rw [avg_normSq,Complex.ofReal_re]
  have hc : Continuous (fun x => Complex.normSq (f x)) := by fun_prop
  have ho : IsOpen (Function.support (fun x => Complex.normSq (f x))) :=
    isOpen_ne_fun hc continuous_const
  rw [integral_pos_iff_support_of_nonneg (fun _ => Complex.normSq_nonneg _)
    (hc.continuousOn.integrableOn_compact (ints_compact v)),Measure.restrict_apply ho.measurableSet]
  exact (ho.inter (ints_open v)).measure_pos _ ⟨k,(Complex.normSq_pos.mpr h).ne',hk⟩

end
end Level23.Adelic.Principal
