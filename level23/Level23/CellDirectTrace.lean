module
public import Level23.CellDirectTraceDerivative

/-! Any identity of the local counting series with a reciprocal
determinant yields all its power traces, without diagonalizability. -/
@[expose] public section
open PowerSeries Module
namespace Level23.Projective
noncomputable section

theorem matrix_trace_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (c : ℕ → ℕ)
    (h : localZeta c * (M.charpolyRev : ℂ⟦X⟧) = 1) (n : ℕ) (hn : 0 < n) :
    (M^n).trace = (c n : ℂ) := by
  have he := congrArg (fun z : ℂ⟦X⟧ => d⁄dX z) h
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,localZeta_diff,differential,derivative_one] at he
  have hh : (traceResolvent M).trace = d⁄dX (logSeries c) := by
    linear_combination -(traceResolvent M).trace * h + d⁄dX (logSeries c) * h - he
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← traceResolvent_coeff,hh,logSeries_derivative]

theorem trace_formula {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (T : Module.End k V) (σ : k →+* ℂ) (c : ℕ → ℕ)
    (h : localZeta c * (((T.charpoly.reverse).map σ : Polynomial ℂ) : ℂ⟦X⟧) = 1)
    (n : ℕ) (hn : 0 < n) :
    σ (LinearMap.trace k V (T^n)) = (c n : ℂ) := by
  let b := Module.finBasis k V
  rw [← LinearMap.charpoly_toMatrix T b,Matrix.reverse_charpoly,
    ← LineB.Local.charpoly_change] at h
  have he := matrix_trace_formula _ c h n hn
  rw [← map_pow, RingHom.mapMatrix_apply,← AddMonoidHom.map_trace] at he
  rw [LinearMap.trace_eq_matrix_trace _ b,← LinearMap.toMatrix_pow]
  exact he

end
end Level23.Projective
