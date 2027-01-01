module
public import Level23.LocalDouble
public import Level23.PlaceCompact
public import Level23.UnitaryPrime
public import Level23.AdelicPolynomial

/-! The local operator as a vector-valued Haar integral on GL₂(ℚₚ). -/
@[expose] public section
open NumberField MeasureTheory OMA.P_mo_398280_R1_H4
open scoped Classical Topology
namespace Level23.Adelic.Orbit
open Automorphic
noncomputable section

variable (v : Place)
local instance (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

scoped instance localMeasurable : MeasurableSpace (G (localRing v)) := borel _
scoped instance localBorel : BorelSpace (G (localRing v)) := ⟨rfl⟩
scoped instance localCompact : LocallyCompactSpace (G (localRing v)) :=
  (levelP_compact v).locallyCompactSpace_of_mem_nhds_of_group
    ((levelP_open v).mem_nhds (levelP v).one_mem)

def localPositive : TopologicalSpace.PositiveCompacts (G (localRing v)) :=
  ⟨⟨levelP v,levelP_compact v⟩,1,mem_interior_iff_mem_nhds.mpr
    ((levelP_open v).mem_nhds (levelP v).one_mem)⟩

def localHaar : Measure (G (localRing v)) := Measure.haarMeasure (localPositive v)
instance : (localHaar v).IsHaarMeasure := by unfold localHaar; infer_instance

theorem level_mass : localHaar v (levelP v) = 1 :=
  Measure.haarMeasure_self (K₀ := localPositive v)

theorem local_mass (i : Ixp v) : localHaar v (localCoset v i) = 1 := by
  unfold localCoset
  rw [measure_preimage_mul]
  exact level_mass v

variable (B : Automorphic.Form)

def heckeVector : B.H :=
  ∫ y in localSupport v, B.π (embedP v y) B.vector ∂localHaar v

theorem local_convolution : heckeVector v B =
    ∑ i : Ixp v, B.π (embedP v (primeShift v i)) B.vector := by
  let f (y : G (localRing v)) := B.π (embedP v y) B.vector
  have he (i : Ixp v) : Set.EqOn f (fun _ => f (primeShift v i)) (localCoset v i) := by
    intro y hy
    have e : y = primeShift v i * ((primeShift v i)⁻¹ * y) :=
      (mul_inv_cancel_left _ _).symm
    change B.π (embedP v y) B.vector = _
    rw [e,map_mul,B.mul_act,B.fixedP _ _ hy]
  have hm (i : Ixp v) : MeasurableSet (localCoset v i) :=
    ((levelP_open v).preimage (continuous_const.mul continuous_id)).measurableSet
  have hi (i : Ixp v) : IntegrableOn f (localCoset v i) (localHaar v) := by
    rw [integrableOn_congr_fun (he i) (hm i)]
    exact integrableOn_const (by rw [local_mass]; simp)
  change (∫ y in localSupport v, f y ∂localHaar v) = _
  rw [local_cover,integral_iUnion_fintype hm (fun _ _ h => local_disjoint v h) hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [setIntegral_congr_fun (hm i) (he i),setIntegral_const]
  simp [Measure.real,local_mass,f]

theorem local_eigen : heckeVector v B =
    ((Real.sqrt (prime v) : ℂ) * (e (prime v) : ℂ)) • B.vector := by
  rw [local_convolution,local_hecke]

def localTrace : ℂ :=
  inner ℂ B.vector (heckeVector v B) / inner ℂ B.vector B.vector / (Real.sqrt (prime v) : ℂ)

theorem localTrace_eq : localTrace v B = (e (prime v) : ℂ) := by
  have hn : (Real.sqrt (prime v) : ℂ) ≠ 0 := by
    have hp : (0 : ℝ) < prime v := by exact_mod_cast (hpv v).pos
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  rw [localTrace,local_eigen,inner_smul_right,mul_div_cancel_right₀ _ B.self_ne_zero,
    mul_div_cancel_left₀ _ hn]

end
end Level23.Adelic.Orbit
