module
public import Level23.Continuation
public import Level23.PrimeProduct

/-! The inverse Euler product converges as well, so the product for the
continued eta L-function cannot vanish in Re(s) > 1. -/

@[expose] public section

open OMA.P_mo_398280_R1_H4
namespace Level23
noncomputable section

private theorem denom_error_bound (p : Nat.Primes) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖primeDenom p z - 1‖ ≤ 3 * ‖z‖ := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have h : ‖(e p : ℂ)‖ ≤ 2 ∧ ‖(chi23Val p : ℂ)‖ ≤ 1 := by
    rcases HeckeRelation.cubic_data p.val with
      ⟨_,ha,hb⟩ | ⟨_,ha,hb⟩ | ⟨_,ha,hb⟩ | ⟨_,ha,hb⟩ <;> norm_num [ha,hb]
  rw [primeDenom_eq, show ∀ a b : ℂ, 1 - a + b - 1 = b - a by intros; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow]
  calc
    _ ≤ 1 * ‖z‖^2 + 2 * ‖z‖ := by gcongr; exacts [h.2, h.1]
    _ ≤ 3 * ‖z‖ := by nlinarith [norm_nonneg z]

/-- Convergence of the product of the local denominators themselves. -/
theorem primeDenom_multipliable {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun p : Nat.Primes ↦ primeDenom p ((p.val : ℂ) ^ (-s))) := by
  have hs' : (-s).re < -1 := by simpa using hs
  have hsum : Summable (fun p : Nat.Primes ↦
      ‖primeDenom p ((p.val : ℂ) ^ (-s)) - 1‖) := by
    refine ((Nat.Primes.summable_rpow.mpr hs').mul_left 3).of_nonneg_of_le
      (fun p ↦ norm_nonneg _) ?_
    intro p
    have hz : ‖(p.val : ℂ) ^ (-s)‖ = (p.val : ℝ) ^ (-s).re :=
      Complex.norm_natCast_cpow_of_pos p.property.pos _
    have hle : ‖(p.val : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [hz]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.property.one_le)
        (by linarith)
    exact (denom_error_bound p _ hle).trans_eq (congrArg (3 * ·) hz)
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum

/-- Zero-free half-plane for the entire continuation. -/
theorem etaL_ne_zero_right {s : ℂ} (hs : 1 < s.re) : etaL s ≠ 0 := by
  have hprod := (eta_euler_product hs).mul (primeDenom_multipliable hs).hasProd
  have hone (p : Nat.Primes) :
      (primeDenom p ((p.val : ℂ) ^ (-s)))⁻¹ * primeDenom p ((p.val : ℂ) ^ (-s)) = 1 :=
    inv_mul_cancel₀ (primeDenom_ne_zero hs p p.property)
  simp only [hone] at hprod
  have h := hprod.unique hasProd_one
  rw [etaL_eq_series hs]
  intro hz
  simp [hz] at h

end
end Level23
