module
public import Level23.CellDirectTrace
public import Level23.CellArtDet

/-! A finite criterion for equality of Euler polynomials in arbitrary rank.
The two spaces can have different dimensions and the matrices need not
be invertible or semisimple. No trace in degree zero is required. -/
@[expose] public section
open Level23.Projective PowerSeries
namespace Level23.LineB.Moments
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι ι ℂ) (N : Matrix κ κ ℂ)

theorem at_zero : M.charpolyRev.coeff 0 = 1 := by
  simpa only [Polynomial.coeff_zero_eq_eval_zero] using M.eval_charpolyRev

theorem degree : M.charpolyRev.natDegree ≤ Fintype.card ι := by
  rw [← Matrix.reverse_charpoly, ← M.charpoly_natDegree_eq_dim]
  exact Polynomial.reverse_natDegree_le _

theorem recover {d : ℕ} (h : ∀ i : ℕ, 0 < i → i ≤ d → (M^i).trace = (N^i).trace) :
    ∀ i ≤ d, M.charpolyRev.coeff i = N.charpolyRev.coeff i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => rw [at_zero,at_zero]
    | succ n =>
      have he : coeff n (d⁄dX (M.charpolyRev : ℂ⟦X⟧)) =
          coeff n (d⁄dX (N.charpolyRev : ℂ⟦X⟧)) := by
        rw [differential,differential,coeff_mul,coeff_mul]
        apply Finset.sum_congr rfl
        intro ij hij
        have hsum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [map_neg,map_neg,Polynomial.coeff_coe,Polynomial.coeff_coe,
          traceResolvent_coeff,traceResolvent_coeff,ih ij.1 (by omega) (by omega),
          h (ij.2+1) (by omega) (by omega)]
      rw [coeff_derivative,coeff_derivative,Polynomial.coeff_coe,Polynomial.coeff_coe] at he
      exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n : (n : ℂ) + 1 ≠ 0) he

theorem determinant {d : ℕ} (hm : Fintype.card ι ≤ d) (hn : Fintype.card κ ≤ d)
    (h : ∀ i : ℕ, 0 < i → i ≤ d → (M^i).trace = (N^i).trace) :
    M.charpolyRev = N.charpolyRev := by
  apply Polynomial.ext
  intro i
  by_cases hi : i ≤ d
  · exact recover M N h i hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((degree M).trans hm |>.trans_lt (by omega)),
    Polynomial.coeff_eq_zero_of_natDegree_lt ((degree N).trans hn |>.trans_lt (by omega))]

theorem converse (h : M.charpolyRev = N.charpolyRev) (i : ℕ) (hi : 0 < i) :
    (M^i).trace = (N^i).trace := by
  have he := congrArg (fun P : Polynomial ℂ => d⁄dX (P : ℂ⟦X⟧)) h
  rw [differential,differential,← h] at he
  have hn : (M.charpolyRev : ℂ⟦X⟧) ≠ 0 := by
    intro hz
    have := congrArg (coeff 0) hz
    rw [Polynomial.coeff_coe,at_zero,map_zero] at this
    exact one_ne_zero this
  have ht := mul_left_cancel₀ (neg_ne_zero.mpr hn) he
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [← traceResolvent_coeff,← traceResolvent_coeff,ht]

theorem scaled {d : ℕ} (c : ℂ) (hm : Fintype.card ι ≤ d) (hn : Fintype.card κ ≤ d) :
    M.charpolyRev = N.charpolyRev.comp (Polynomial.C c * Polynomial.X) ↔
      ∀ i : ℕ, 0 < i → i ≤ d → (M^i).trace = c^i * (N^i).trace := by
  rw [← Tate.det_scale]
  constructor
  · intro he i hi _
    simpa only [smul_pow,Matrix.trace_smul,smul_eq_mul] using converse M _ he i hi
  intro hh
  apply determinant M _ hm hn
  intro i hi hle
  simpa only [smul_pow,Matrix.trace_smul,smul_eq_mul] using hh i hi hle

end
end Level23.LineB.Moments
