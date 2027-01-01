module
public import Level23.FamTheta

/-! The mean and dilation calculation of HeckeSeries, for the whole family.
Adapted from the weight-two calculation by @evnsnclr in Level23.Eta,
Left to Solve, mo-131814, Apache-2.0. See NOTICE and LICENSE. -/
@[expose] public section
open UpperHalfPlane OMA.Mo131814
namespace Level23.Artin.CubicFamily
noncomputable section
variable (m : Parameter) (D : ℤ)
def hecke (p : ℕ) (hp : p.Prime) (f : ℍ → ℂ) (z : ℍ) :=
  (∑ b : Fin p, (p : ℂ)⁻¹ * f (heckeR p hp (some b) • z)) +
    (detTerm m D p : ℂ) * f (heckeR p hp none • z)

private theorem hasSum_mean (p : ℕ) (hp : p.Prime) (z : ℍ) :
    HasSum (fun n ↦ (fourier m D (p * n) : ℂ) * qOne z ^ n)
      (∑ b : Fin p, (p : ℂ)⁻¹ * theta m D (heckeR p hp (some b) • z)) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let w := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (p : ℂ))
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hw : w ^ p = qOne z := by
    rw [show w = Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (p : ℂ)) by rfl,
      ← Complex.exp_nat_mul]
    unfold qOne Function.Periodic.qParam
    congr 1
    simp only [Complex.ofReal_one, div_one]
    field_simp
  have hζ (b : Fin p) : qOne ((heckeR p hp (some b) • z : ℍ) : ℂ) = w * ζ ^ b.val := by
    unfold qOne Function.Periodic.qParam
    rw [heckeR_smul_some]
    simp only [Complex.ofReal_one, div_one, w, ζ, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  let term (n : ℕ) := if p ∣ n then (fourier m D n : ℂ) * w ^ n else 0
  have hterm : HasSum term (∑ b : Fin p, (p : ℂ)⁻¹ * theta m D (heckeR p hp (some b) • z)) := by
    have hs := (hasSum_sum (s := (Finset.univ : Finset (Fin p))) fun b _ ↦
      theta_sum m D (heckeR p hp (some b) • z)).mul_left ((p : ℂ)⁻¹)
    rw [Finset.mul_sum] at hs
    apply hs.congr_fun
    intro n
    have hb (b : Fin p) : (w * ζ ^ b.val) ^ n = w ^ n * (ζ ^ n) ^ b.val := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm b.val n, pow_mul]
    simp only [hζ, hb, ← mul_assoc, ← Finset.mul_sum]
    rw [OMA.Mo131814.sum_roots p hp.ne_zero n]
    by_cases h : p ∣ n
    · simp only [term, h, ↓reduceIte]
      field_simp
    · simp [term, h]
  have hinj : Function.Injective (fun n : ℕ ↦ p * n) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h
  have hs := (hinj.hasSum_iff (f := term) (fun n hn ↦ by
    have hn' : ¬ p ∣ n := fun ⟨d, hd⟩ ↦ hn ⟨d, hd.symm⟩
    simp [term, hn'])).mpr hterm
  apply hs.congr_fun
  intro n
  simp [term, pow_mul, hw]

private theorem hasSum_dilation (p : ℕ) (hp : p.Prime) (z : ℍ) :
    HasSum (fun n ↦ (if p ∣ n then (detTerm m D p : ℂ) * (fourier m D (n / p) : ℂ) else 0)
        * qOne z ^ n)
      ((detTerm m D p : ℂ) * theta m D (heckeR p hp none • z)) := by
  let term (n : ℕ) :=
    (if p ∣ n then (detTerm m D p : ℂ) * (fourier m D (n / p) : ℂ) else 0) * qOne z ^ n
  change HasSum term _
  have hinj : Function.Injective (fun n : ℕ ↦ p * n) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h
  apply (hinj.hasSum_iff (fun n hn ↦ by
    have hn' : ¬ p ∣ n := fun ⟨d, hd⟩ ↦ hn ⟨d, hd.symm⟩
    simp [term, hn'])).mp
  have hs := (theta_sum m D (heckeR p hp none • z)).mul_left ((detTerm m D p : ℂ))
  have hq : qOne ((heckeR p hp none • z : ℍ) : ℂ) = qOne z ^ p := by
    unfold qOne Function.Periodic.qParam
    rw [← Complex.exp_nat_mul, heckeR_smul_none]
    simp only [Complex.ofReal_one, div_one]
    congr 1
    ring
  apply hs.congr_fun
  intro n
  simp [term, hq, Nat.mul_div_cancel_left n hp.pos, pow_mul, mul_assoc]

/-- Actual Hecke translates on the upper half plane, including U at the level. -/
theorem hecke_theta (p : ℕ) (hp : p.Prime) (z : ℍ) :
    hecke m D p hp (theta m D) z = (fourier m D p : ℂ) * theta m D z := by
  apply ((hasSum_mean m D p hp z).add (hasSum_dilation m D p hp z)).unique
  refine ((theta_sum m D z).mul_left (fourier m D p : ℂ)).congr_fun ?_
  intro n
  have h := congrArg (Int.cast : ℤ → ℂ) (fourier_law m D p hp n)
  simp only [Int.cast_add,Int.cast_mul,apply_ite Int.cast,Int.cast_zero] at h
  simp only [← mul_assoc,← add_mul, h]

theorem hecke_bad (p : ℕ) (hp : p.Prime) (hd : p ∣ D.natAbs) (z : ℍ) :
    ∑ b : Fin p, (p : ℂ)⁻¹ * theta m D (heckeR p hp (some b) • z) = theta m D z := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := hecke_theta m D p hp z
  simpa [hecke,(det_zero m D p).mpr hd,fourier_prime m D hp,code,hp,hd] using h

end
end Level23.Artin.CubicFamily
