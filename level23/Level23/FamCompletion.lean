module
public import Level23.FamMellin
public import Level23.ArtinCompletion

/-! From inversion on the imaginary axis to two entire functions, with
no choice of a meromorphic value at the gamma poles. -/
@[expose] public section
open Complex
namespace Level23.Artin.CubicFamily
noncomputable section

variable (m : Parameter) (D : ℤ)
def Inverts (N : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → vertical m D (1/(N*t)) = (↑(Real.sqrt N * t) : ℂ) * vertical m D t

def complete (N : ℝ) (s : ℂ) := 2 * mellin (ray m D N) s
def ordinary (N : ℝ) (s : ℂ) := mellin (ray m D N) s * ((width N : ℂ)^s)⁻¹ * (Gamma s)⁻¹

variable {N : ℝ} (hn : 0 < N)
include hn

theorem gamma_factor (s : ℂ) :
    (↑(Real.sqrt N) : ℂ) ^ s * (Gammaℝ s * Gammaℝ (s + 1)) =
      2 * ((width N : ℂ) ^ s * Gamma s) := by
  have he : (width N : ℂ) ^ s = (↑(Real.sqrt N) : ℂ) ^ s / (2 * ↑Real.pi) ^ s := by
    simpa only [width, ofReal_div, ofReal_mul, ofReal_ofNat] using
      div_cpow_ofReal_nonneg ((Real.sqrt_pos.mpr hn).le) (show 0 ≤ 2 * Real.pi by positivity) s
  rw [Gammaℝ_mul_Gammaℝ_add_one, Gammaℂ_def, cpow_neg, he, div_eq_mul_inv]
  ring

theorem complete_series {s : ℂ} (hs : 1 < s.re) :
    complete m D N s = (↑(Real.sqrt N) : ℂ)^s * (Gammaℝ s * Gammaℝ (s+1)) * seriesL m D s := by
  rw [complete,ray_mellin_eq m D hn hs,gamma_factor hn,mul_assoc (2 : ℂ)]

theorem width_pow_ne (s : ℂ) : (width N : ℂ) ^ s ≠ 0 :=
  cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (width_pos hn).ne'))

theorem ordinary_series {s : ℂ} (hs : 1 < s.re) :
    ordinary m D N s = seriesL m D s := by
  have h := Gamma_ne_zero_of_re_pos (lt_trans zero_lt_one hs)
  rw [ordinary,ray_mellin_eq m D hn hs]
  field_simp [width_pow_ne hn s]

theorem ordinary_product {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (denom m D p ((p.val : ℂ) ^ (-s)))⁻¹)
      (ordinary m D N s) := by
  rw [ordinary_series m D hn hs]
  exact euler_product m D hs

variable {m D} (hi : Inverts m D N)

def pairFE : WeakFEPair ℂ where
  f := ray m D N
  g := ray m D N
  k := 1
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := ray_integrable m D hn
  hg_int := ray_integrable m D hn
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq t ht := by
    change 0 < t at ht
    have h := hi (t / Real.sqrt N) (by positivity)
    have hn' := Real.sqrt_pos.mpr hn
    have hs := Real.sq_sqrt hn.le
    rw [show 1 / (N * (t / Real.sqrt N)) = t⁻¹ / Real.sqrt N by field_simp; nlinarith,
      show Real.sqrt N * (t/Real.sqrt N) = t by field_simp] at h
    simpa only [ray, one_div, one_mul, Real.rpow_one, smul_eq_mul] using h
  hf_top r := by simpa only [sub_zero] using ray_decay m D hn r
  hg_top r := by simpa only [sub_zero] using ray_decay m D hn r

include hi
theorem strong : IsStrongFEPair (pairFE hn hi) := ⟨rfl,rfl⟩

theorem mellin_entire : Differentiable ℂ (mellin (ray m D N)) := by
  have h := (strong hn hi).differentiable_Λ
  rw [(strong hn hi).Λ_eq] at h
  exact h

theorem ordinary_entire : Differentiable ℂ (ordinary m D N) := by
  have h : Differentiable ℂ (fun s : ℂ ↦ (width N : ℂ) ^ s) :=
    differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr (width_pos hn).ne'))
  exact ((mellin_entire hn hi).mul (h.inv (width_pow_ne hn))).mul differentiable_one_div_Gamma

theorem complete_entire : Differentiable ℂ (complete m D N) :=
  (mellin_entire hn hi).const_mul _

theorem reflection (s : ℂ) : complete m D N (1 - s) = complete m D N s := by
  have h := (pairFE hn hi).functional_equation s
  rw [(strong hn hi).Λ_eq, (strong hn hi).symm_Λ_eq] at h
  change mellin (ray m D N) (↑(1 : ℝ) - s) = (1 : ℂ) • mellin (ray m D N) s at h
  rw [ofReal_one,one_smul] at h
  rw [complete,complete,h]

end
end Level23.Artin.CubicFamily
