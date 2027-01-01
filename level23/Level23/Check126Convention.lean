module
public import Level23.Check126Cubic
public import Level23.CellShift

/-! Arithmetic and geometric normalization tests in Lean.
The conductor at a translated argument changes by a constant. -/
@[expose] public section
open NumberField Level23.Artin Complex
open scoped Topology
namespace Level23.LineB.Conventions
open Tate
noncomputable section

local instance primeFact : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Qbar" => AlgebraicClosure ℚ

theorem character_continuous {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    Continuous (character ζ hζ) := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous (fun g => (cyclo 7 g).val) :=
    Units.continuous_val.comp (cyclo_continuous 7)
  filter_upwards [hc.continuousAt (x := x) (Metric.ball_mem_nhds _ zero_lt_one)] with y hy
  change dist (cyclo 7 y).val (cyclo 7 x).val < 1 at hy
  have he : PadicInt.toZMod (cyclo 7 y).val = PadicInt.toZMod (cyclo 7 x).val := by
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton,← PadicInt.norm_lt_one_iff_dvd]
    rwa [dist_eq_norm] at hy
  change ζ ^ (exponent (PadicInt.toZMod (cyclo 7 y).val)).val =
    ζ ^ (exponent (PadicInt.toZMod (cyclo 7 x).val)).val
  rw [he]

/-- At the same prime, these reciprocal polynomials have distinct traces. -/
theorem witness :
    ∃ (χ : Absolute →* ℂ) (Q : Ideal (𝓞 Qbar)) (g : Absolute),
      Continuous χ ∧ (Set.range χ).Finite ∧ (∀ s, χ s ^ 3 = 1) ∧
      Q.IsPrime ∧ Q.LiesOver (Ideal.span {(2 : ℤ)}) ∧ IsArithFrobAt ℤ g Q ∧
      (∀ h ∈ Q.inertia Absolute, χ h = 1) ∧
      χ g ≠ χ g⁻¹ ∧ χ g * χ g⁻¹ = 1 := by
  have hp : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : (Ideal.span {((2 : ℕ) : ℤ)}).IsPrime := Ideal.isPrime_span_singleton_of_prime
    (Nat.prime_iff_prime_int.mp hp.out)
  obtain ⟨⟨Q,hQ,hpQ⟩⟩ := (Ideal.span {((2 : ℕ) : ℤ)}).nonempty_primesOver (S := 𝓞 Qbar)
  obtain ⟨g,hg⟩ := frob_exists Q 2
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ 3
  have h2 : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa using hpQ
  refine ⟨character ζ hζ,Q,g,character_continuous hζ,finite hζ,cubed hζ,hQ,h2,hg,
    fun _ hi => inertia hζ Q (p := 2) (by decide) hi,(at_two hζ Q hg).2.2,?_⟩
  rw [← map_mul,mul_inv_cancel,map_one]

theorem conductor (N : ℝ) (hN : 0 < N) (s k : ℂ) :
    (N : ℂ) ^ (s / 2) = (N : ℂ) ^ (k / 4) * (N : ℂ) ^ ((s - k/2) / 2) := by
  rw [← Complex.cpow_add _ _ (ofReal_ne_zero.mpr hN.ne')]
  congr 1
  ring

theorem level23 (s : ℂ) :
    (23 : ℂ) ^ (s/2) = (Real.sqrt 23 : ℂ) * (23 : ℂ) ^ ((s-1)/2) := by
  have h := conductor 23 (by norm_num) s 2
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]
  norm_num at h ⊢
  convert h using 2

end
end Level23.LineB.Conventions
