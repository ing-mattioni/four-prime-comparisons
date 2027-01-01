module
public import Level23.FamSieve
public import Level23.FamLocalBase
public import Level23.FamAnalytic

/-! Local-to-global identification with the ideal theta coefficients. -/
@[expose] public section
open NumberField PowerSeries
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section

variable {K : Type} [Field K] [NumberField K]

def weight (c : ClassGroup (𝓞 K) →* ℂ) : Ideal (𝓞 K) →*₀ ℂ where
  toFun := classValue c
  map_zero' := classValue_zero _
  map_one' := classValue_one _
  map_mul' := classValue_mul _

def thetaCoeff (c : ClassGroup (𝓞 K) →* ℂ) (n : ℕ) : ℂ :=
  ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq n).toFinset, classValue c I

variable (m : Parameter) (D : ℤ)
open Polynomial in
def LocalEquality (c : ClassGroup (𝓞 K) →* ℂ) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime],
    (∏ I ∈ IdealSieve.above K p, (1 - Polynomial.C (classValue c I) *
      Polynomial.X ^ I.inertiaDeg ℤ)) = (explicitEuler m D p).map (Int.castRingHom ℂ)

theorem local_inverse (p : ℕ) [hp : Fact p.Prime] :
    mk (fun k : ℕ => (fourier m D (p^k) : ℂ)) *
    ((explicitEuler m D p).map (Int.castRingHom ℂ) : PowerSeries ℂ) = 1 := by
  rw [euler_formula]
  simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,Int.coe_castRingHom,
    Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, mul_add, mul_sub, mul_one, ← mul_assoc]
  have shift (f : PowerSeries ℂ) (n : ℕ) :
      coeff n (f * X) = if 1 ≤ n then coeff (n-1) f else 0 := by
    simpa only [pow_one] using coeff_mul_X_pow' f 1 n
  apply PowerSeries.ext
  intro n
  rw [map_add, map_sub, shift, coeff_mul_X_pow', coeff_mul_C, coeff_mul_C, coeff_mk,
    coeff_mk, coeff_mk, coeff_one]
  match n with
  | 0 => norm_num [fourier_one]
  | 1 => norm_num [fourier_one]
  | k + 2 =>
    simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega,
      show k + 2 ≠ 0 by omega, ↓reduceIte, show k + 2 - 1 = k + 1 by omega,
      show k + 2 - 2 = k by omega]
    rw [recurrence m D hp.out k,Int.cast_sub,Int.cast_mul,Int.cast_mul]
    ring

variable {c : ClassGroup (𝓞 K) →* ℂ}

theorem theta_step (h : LocalEquality m D c) {p n : ℕ} [Fact p.Prime]
    (hn : ¬ p ∣ n) (k : ℕ) :
    thetaCoeff c (p^k * n) = thetaCoeff c n * fourier m D (p^k) := by
  have hd := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) (h p)
  rw [map_prod] at hd
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,Polynomial.coe_C] at hd
  have e := Weighted.remove_all (weight c) hn
  change _ * (∏ I ∈ IdealSieve.above K p, (1 - C (classValue c I) * X ^ I.inertiaDeg ℤ)) = _ at e
  rw [hd] at e
  have q := congrArg (fun x : PowerSeries ℂ => x * mk (fun i => (fourier m D (p^i) : ℂ))) e
  rw [mul_assoc, mul_comm _ (mk _), local_inverse, mul_one] at q
  have f := congrArg (coeff k) q
  rw [coeff_mk,coeff_C_mul,coeff_mk] at f
  exact f

/-- All integral ideals, including norms sharing factors with the conductor or index. -/
theorem theta_coefficients (h : LocalEquality m D c) (n : ℕ) :
    thetaCoeff c n = (fourier m D n : ℂ) := by
  induction n using Nat.recOnPrimePow with
  | zero =>
    rw [fourier_zero,Int.cast_zero]
    exact Weighted.at_zero (weight c)
  | one =>
    rw [fourier_one,Int.cast_one]
    exact Weighted.at_one (weight c)
  | prime_pow_mul n p k hp hn _ ih =>
    let _ : Fact p.Prime := ⟨hp⟩
    rw [theta_step m D h hn,ih,fourier_mul m D ((hp.coprime_iff_not_dvd.mpr hn).pow_left k),
      Int.cast_mul,mul_comm]

end
end Level23.Artin.CubicFamily
