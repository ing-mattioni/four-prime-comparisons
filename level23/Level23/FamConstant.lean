module
public import Level23.FamConstantMean

/-! The global constant term is an integral over the actual compact quotient ℚ ∖ 𝔸.
A common averaging interval is obtained from the compact adelic fundamental box.
No uniform structural assumption on the rational representatives is used. -/
@[expose] public section

open NumberField Topology Filter Matrix.GeneralLinearGroup MeasureTheory UpperHalfPlane
open OMA.P_mo_398280_R1_H4
namespace Level23.Adelic.LevelN
noncomputable section

variable {N : ℕ} [NeZero N] (f : Form N)

theorem unip_left (x : G A) (a : A) (q : ℚ) :
    lift f (upperRightHom (inj q + a) * x) = lift f (upperRightHom a * x) := by
  rw [AddChar.map_add_eq_mul,upper_diag,mul_assoc,left]

def along (x : G A) : CircleA → ℂ :=
  Quotient.lift (fun a : A => lift f (upperRightHom a * x)) (by
    intro a b hab
    obtain ⟨q,hq⟩ := QuotientAddGroup.eq.mp (Quotient.sound hab)
    change inj q = -a + b at hq
    simpa [hq,add_comm,add_assoc] using (unip_left f x a q).symm)

theorem along_cont (x : G A) : Continuous (along f x) :=
  (QuotientAddGroup.isQuotientMap_mk principal).continuous_iff.mpr
    ((lift_continuous f).comp (continuous_upperRightHom.mul continuous_const))

theorem global_interval (x : G A) : ∃ h : ℝ, 0 < h ∧ ∀ z : CircleA,
    (∫ t in (0:ℝ)..h, along f x (πA (embedReal t) + z)) = 0 := by
  have hc : Continuous (fun a : A => upperRightHom a * x) :=
    continuous_upperRightHom.mul continuous_const
  obtain ⟨h,hh,hm⟩ := compact_mean f (box_compact.image hc)
  refine ⟨h,hh,fun z => ?_⟩
  obtain ⟨a,ha,rfl⟩ := (show z ∈ πA '' box by rw [box_surj]; trivial)
  have he (t : ℝ) : along f x (πA (embedReal t) + πA a) =
      lift f (realUnip t * (upperRightHom a * x)) := by
    rw [← map_add]
    change lift f (upperRightHom (embedReal t + a) * x) = _
    rw [AddChar.map_add_eq_mul,upper_real,mul_assoc]
  simp_rw [he]
  exact hm _ ⟨a,ha,rfl⟩

theorem constant_term (x : G A) (ν : Measure CircleA) [IsFiniteMeasure ν]
    [ν.IsAddLeftInvariant] : (∫ z, along f x z ∂ν) = 0 := by
  obtain ⟨h,hh,hav⟩ := global_interval f x
  let φ (z : CircleA) (t : ℝ) := along f x (πA (embedReal t) + z)
  have hπ : Continuous πA := QuotientAddGroup.continuous_mk
  have hc : Continuous (Function.uncurry φ) := (along_cont f x).comp
    (((hπ.comp embedReal_cont).comp continuous_snd).add continuous_fst)
  have hi : Integrable (Function.uncurry φ) (ν.prod (volume.restrict (Set.Ioc 0 h))) := by
    have H := hc.continuousOn.integrableOn_compact (μ := ν.prod volume)
      (isCompact_univ.prod (isCompact_Icc (a := 0) (b := h)))
    have h' := H.mono_set (Set.prod_mono (Set.Subset.refl _) Set.Ioc_subset_Icc_self)
    rw [IntegrableOn, ← Measure.prod_restrict,Measure.restrict_univ] at h'
    exact h'
  have H := integral_integral_swap hi
  have h1 (z : CircleA) : (∫ t in Set.Ioc 0 h, φ z t) = 0 := by
    rw [← intervalIntegral.integral_of_le hh.le]
    exact hav z
  have h2 (t : ℝ) : (∫ z, φ z t ∂ν) = ∫ z, along f x z ∂ν :=
    integral_add_left_eq_self (along f x) _
  simp_rw [h1,h2] at H
  rw [integral_zero, ← intervalIntegral.integral_of_le hh.le,intervalIntegral.integral_const,
    sub_zero] at H
  exact (smul_eq_zero.mp H.symm).resolve_left hh.ne'

theorem cuspidal (x : G A) : (∫ z, along f x z ∂μ) = 0 := by
  unfold μ
  exact constant_term f x _

end
end Level23.Adelic.LevelN
