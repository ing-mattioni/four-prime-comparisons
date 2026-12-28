import Isolated.Spectral

/-!
# Prefix lengths and tempered parameters

The candidate is fixed by the two normalized pairs. The constant coefficient
is automatic, so zero means that no nonconstant coefficient is needed.
-/
noncomputable section
namespace Isolated.Parameter
open Euler

/-- A real trace in the tempered interval is realized on the unit circle. -/
theorem unit_pair (x : ℝ) (hx : x^2 ≤ 4) :
    ∃ u : Pair x, ‖u.a‖ = 1 ∧ ‖u.b‖ = 1 := by
  let y := Real.sqrt (4-x^2)
  have hy : y^2 = 4-x^2 := Real.sq_sqrt (by linarith)
  let a : ℂ := ⟨x/2,y/2⟩
  let b : ℂ := ⟨x/2,-(y/2)⟩
  have hm : a*b = 1 := by
    apply Complex.ext <;> simp only [a,b,Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im]
    · linear_combination hy/4
    · ring
  have ha : a+b = (x:ℂ) := by
    apply Complex.ext <;> simp [a,b]
  refine ⟨⟨a,b,hm,ha⟩, ?_, ?_⟩
  · change ‖a‖ = 1
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    dsimp [a]
    linear_combination hy/4
  · change ‖b‖ = 1
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    dsimp [b]
    linear_combination hy/4

/-- Number of initial nonconstant coefficients for the explicit candidate. -/
def threshold (m : ℕ) := if m ≤ 4 then 0 else count m

/-- Uniform sufficiency over all aligned pairs at a fixed nonzero scale. -/
def sufficesAt (b : ℂ) (m k : ℕ) : Prop :=
  ∀ {x z : ℝ} (u : Pair x) (q : Pair z), x = z ∨ paired x z →
    (∀ i ≤ k, (poly (scale b (sym u m))).coeff i =
      (poly (scale b (row u q (Fusion.v m)))).coeff i) →
    (scale b (sym u m)).Perm (scale b (row u q (Fusion.v m)))

theorem enough {b : ℂ} (hb : b ≠ 0) (m k : ℕ) (hk : threshold m ≤ k) :
    sufficesAt b m k := by
  intro x z u q ha h
  by_cases hm : m ≤ 4
  · rw [← iff_perm _ _ (by simp [scale,sym_length,row_length]), euler_iff u q hb,
      candidate_local ha]
    exact fun _ => Or.inl hm
  · simp only [threshold,if_neg hm] at hk
    exact (local_spectrum u q ha hb m).mp (fun i hi => h i (hi.trans hk))

theorem diagonal_prefix {b : ℂ} (hb : b ≠ 0) {x : ℝ} (u : Pair x) (m : ℕ) :
    (poly (scale b (sym u m))).coeff 1 =
      (poly (scale b (row u u (Fusion.v m)))).coeff 1 ↔ hit x m := by
  have e := coeff_iff hb (sym_rep u b m) (row_rep u u b m) 1
  constructor
  · intro h
    have hh := e.mp (by
      intro i hi
      interval_cases i
      · simp
      · exact h) 1 le_rfl (by decide)
    simpa [on_diagonal,hit] using hh
  · intro h
    exact e.mpr (by
      intro i hi hi'
      rw [show i = 1 by omega, c_one, on_diagonal]
      exact h) 1 le_rfl

theorem diagonal_perm {b : ℂ} (hb : b ≠ 0) {x : ℝ} (u : Pair x) (m : ℕ) :
    (scale b (sym u m)).Perm (scale b (row u u (Fusion.v m))) ↔ admits x m := by
  rw [← iff_perm _ _ (by simp [scale,sym_length,row_length]), euler_iff u u hb,
    candidate_local (Or.inl rfl)]
  simp

/-- A linear match outside the classified set must already fail at degree two. -/
theorem quadratic_mismatch {b : ℂ} (hb : b ≠ 0) {x : ℝ} (u : Pair x) (m : ℕ)
    (h : hit x m) (hne : ¬ admits x m) :
    (poly (scale b (sym u m))).coeff 2 ≠
      (poly (scale b (row u u (Fusion.v m)))).coeff 2 := by
  intro hh
  apply hne
  apply (diagonal_perm hb u m).mp
  apply (local_spectrum u u (Or.inl rfl) hb m).mp
  intro i hi
  have hi' : i ≤ 2 := hi.trans (by unfold count; split <;> decide)
  interval_cases i
  · simp
  · exact (diagonal_prefix hb u m).mpr h
  · exact hh

/-- An empty prefix cannot suffice in a higher degree. -/
theorem need_positive {b : ℂ} (hb : b ≠ 0) (m : ℕ) (hm : 5 ≤ m) :
    ¬ sufficesAt b m 0 := by
  obtain ⟨u,_⟩ := unit_pair (Real.sqrt 3) (by norm_num)
  intro h
  have ha := (diagonal_perm hb u m).mp (h u u (Or.inl rfl) (by
    intro i hi
    rw [show i = 0 by omega]
    simp))
  norm_num [admits,ordinary,show ¬m ≤ 4 by omega] at ha

end Isolated.Parameter
