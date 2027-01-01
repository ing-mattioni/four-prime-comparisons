module
public import Level23.CellProjProduct
public import Level23.SplBridgeSylvester
public import Mathlib.Algebra.Polynomial.Taylor

/-! The resolvent matrix M + XM² + X²M³ + ... over formal series. -/
@[expose] public section
open PowerSeries
namespace Level23.Projective
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)

def traceResolvent : Matrix ι ι ℂ⟦X⟧ :=
  Matrix.of fun i j => mk fun n => (M^(n+1)) i j

theorem traceResolvent_coeff (n : ℕ) :
    coeff n (traceResolvent M).trace = (M^(n+1)).trace := by
  simp [Matrix.trace,traceResolvent]

theorem resolvent_mul :
    (1 - (X : ℂ⟦X⟧) • C.mapMatrix M) * traceResolvent M = C.mapMatrix M := by
  rw [sub_mul,one_mul,smul_mul_assoc,sub_eq_iff_eq_add]
  apply Matrix.ext
  intro i j
  ext n
  cases n with
  | zero =>
    simp [traceResolvent,Matrix.map_apply]
  | succ n =>
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,coeff_succ_X_mul,
      Matrix.mul_apply,map_sum,RingHom.mapMatrix_apply,Matrix.map_apply,coeff_C_mul,
      traceResolvent,Matrix.of_apply,coeff_mk]
    rw [coeff_C_of_ne_zero (Nat.succ_ne_zero _),zero_add,pow_succ',Matrix.mul_apply]

open Polynomial in
theorem det_linear (R : Type*) [CommRing R] (A B : Matrix ι ι R) :
    (((Polynomial.C.mapMatrix A) - (Polynomial.X : Polynomial R) • Polynomial.C.mapMatrix (A*B)).det).coeff 1 =
    - A.det * B.trace := by
  have he : Polynomial.C.mapMatrix A - (Polynomial.X : Polynomial R) • Polynomial.C.mapMatrix (A*B) =
      Polynomial.C.mapMatrix A * (1 + (Polynomial.X : Polynomial R) • Polynomial.C.mapMatrix (-B)) := by
    rw [map_mul,map_neg,smul_neg,← sub_eq_add_neg,mul_sub,mul_one,mul_smul_comm]
  rw [he,Matrix.det_mul,← RingHom.map_det,Polynomial.coeff_C_mul,
    show (Polynomial.C.mapMatrix (-B)) = (-B).map Polynomial.C from rfl,
    Matrix.coeff_det_one_add_X_smul_one,Matrix.trace_neg,mul_neg,neg_mul]

end
end Level23.Projective
