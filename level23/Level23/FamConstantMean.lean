module
public import Level23.FamAdeleTopology
public import Level23.AdelicCuspidal
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
open NumberField IsDedekindDomain Topology Filter UpperHalfPlane CongruenceSubgroup
open OMA.P_mo_398280_R1_H4 Matrix.GeneralLinearGroup MeasureTheory
open scoped MatrixGroups ModularForm Pointwise
namespace Level23.Adelic.LevelN
noncomputable section

def conjugateGroup (N : ℕ) (q : G ℚ) : Subgroup (G ℝ) :=
  ConjAct.toConjAct (qReal q)⁻¹ • (Gamma1 N : Subgroup (G ℝ))

theorem integer_period (N : ℕ) [NeZero N] (q : G ℚ) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ∈ (conjugateGroup N q).strictPeriods := by
  have H : (conjugateGroup N q).IsArithmetic := by
    unfold conjugateGroup
    rw [← map_inv]
    exact Subgroup.IsArithmetic.conj _ q⁻¹
  have he : upperRightHom (1 : ℝ) ∈ 𝒮ℒ := by
    rw [← Subgroup.mem_strictPeriods_iff,Subgroup.strictPeriods_SL2Z]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨n,hn,_,hm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero H.is_commensurable.1.relIndex_ne_zero he
  refine ⟨n,hn,Subgroup.mem_strictPeriods_iff.mpr ?_⟩
  have h := hm.1
  rwa [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one] at h

variable {N : ℕ} (f : Form N)

theorem real_factor (q : G ℝ) (g : G ℝ) (hg : 0 < (q * g).det.val) (t : ℝ) :
    realValue f (q * (upper t * g)) =
    ((Real.sqrt (q * g).det.val : ℂ) / denom g I) *
      σ q (((f : ℍ → ℂ) ∣[(1:ℤ)] q) (t +ᵥ (g • I))) := by
  let l := upper t * g
  have he : (q * l).det = (q * g).det := by simp [l]
  have hs (z : ℂ) : σ l z = σ q z := by
    have H := σ_mul q l z
    rw [show σ (q*l) z = z by rw [σ,ite_eq_left (show 0 < (q*l).det.val by rw [he]; exact hg)];
                                rfl] at H
    exact (σ q).injective (H.symm.trans (σ_sq q z).symm)
  have hl : denom l I = denom g I := by
    simp [l,denom,upper, Matrix.mul_apply,Fin.sum_univ_two]
  have hI : l • I = t +ᵥ (g • I) := by rw [show l = upper t * g from rfl, mul_smul, upper_action]
  change realValue f (q * l) = _
  rw [realValue,he,mul_smul,denom_cocycle_σ,hs,hl,hI,ModularForm.slash_apply,
       sub_self,zpow_zero,mul_one,zpow_neg_one,map_mul (σ q),σ_sq,map_inv₀]
  ring

theorem realUnip_good {x : G A} {q : G ℚ} (hq : Good N x q) (t : ℝ) :
    Good N (realUnip t * x) q := by
  refine ⟨?_,?_⟩
  · rw [map_mul finitePart,realUnip,finite_join,one_mul]
    exact hq.1
  · rw [map_mul arch,realUnip,arch_join,map_mul,map_mul,det_upper,one_mul,← map_mul]
    exact hq.2

variable [NeZero N]

theorem real_mean {x : G A} {q : G ℚ} (hq : Good N x q) {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ (conjugateGroup N q).strictPeriods) :
    (∫ t in (0:ℝ)..h, lift f (realUnip t * x)) = 0 := by
  let φ : CuspForm (conjugateGroup N q) 1 := CuspForm.translate f (qReal q)
  let z := arch x • I
  let B := (σ (qReal q)).toContinuousLinearEquiv.toContinuousLinearMap
  let c := (Real.sqrt (qReal q * arch x).det.val : ℂ) / denom (arch x) I
  have he (t : ℝ) : lift f (realUnip t * x) = c * B (φ (t +ᵥ z)) := by
    rw [lift_eq f (realUnip_good hq t),map_mul arch,realUnip,arch_join]
    exact real_factor f _ _ hq.2 t
  have hf : Continuous (fun t : ℝ => φ (t +ᵥ z)) := by
    simp_rw [← upper_action]
    exact φ.holo'.continuous.comp ((continuous_upperRightHom (R := ℝ)).smul continuous_const)
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    B.intervalIntegral_comp_comm (hf.intervalIntegrable _ _),classical_mean φ hh hΓ z,map_zero,mul_zero]

/-- Every compact set admits a common horizontal averaging interval. -/
theorem compact_mean {S : Set (G A)} (hs : IsCompact S) :
    ∃ h : ℝ, 0 < h ∧ ∀ x ∈ S, (∫ t in (0:ℝ)..h, lift f (realUnip t * x)) = 0 := by
  classical
  have H : S ⊆ ⋃ q : G ℚ, {x | Good N x q} :=
    fun x _ => Set.mem_iUnion.mpr (decomposition N x)
  obtain ⟨s,hS⟩ := hs.elim_finite_subcover _ (good_open (N := N)) H
  choose n hn hp using integer_period N
  let m := ∏ q ∈ s, n q
  have hN : 0 < m := Finset.prod_pos fun q _ => hn q
  refine ⟨m, by exact_mod_cast hN, fun x hx => ?_⟩
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp (hS hx)
  obtain ⟨hq',he⟩ := Set.mem_iUnion.mp hq
  apply real_mean f (show Good N x q from he) (by exact_mod_cast hN)
  obtain ⟨a,ha⟩ := (show n q ∣ m from Finset.dvd_prod_of_mem _ hq')
  simpa only [ha,Nat.cast_mul,nsmul_eq_mul,mul_comm] using
    (conjugateGroup N q).strictPeriods.nsmul_mem (hp q) a

end
end Level23.Adelic.LevelN
