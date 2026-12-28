import Isolated.Parameter
import Isolated.Tensor

/-!
# Realization of the McKay candidate by explicit local eigenvalue lists

The input consists of two determinant-one pairs with real traces. Both
the actual symmetric power and the candidate are built from these pairs.
No equality of power traces is assumed.
-/
noncomputable section
namespace Isolated.Parameter
open Euler

variable {x z : ℝ} (u : Pair x) (q : Pair z)

/-- The nine constituents in the order used in Fusion. -/
def row (w : Fusion.Vec) : List ℂ :=
  copies w.v0 (sym u 0) ++ copies w.v1 (sym u 1) ++
  copies w.v2 (sym u 2) ++ copies w.v3 (sym u 3) ++
  copies w.v4 (sym u 4) ++ copies w.v5 (tensor (sym u 1) (sym q 2)) ++
  copies w.v6 (tensor (sym u 1) (sym q 1)) ++
  copies w.v7 (sym q 1) ++ copies w.v8 (sym q 2)

theorem row_tr (w : Fusion.Vec) (hw : w.Nonneg) (n : ℕ) :
    tr (row u q w) n = (Fusion.eval w (c x n) (c z n) : ℂ) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := hw
  simp only [row, tr_append, tr_copies h0, tr_copies h1, tr_copies h2,
    tr_copies h3, tr_copies h4, tr_copies h5, tr_copies h6,
    tr_copies h7, tr_copies h8, tr_tensor, sym_tr, Fusion.eval]
  norm_num [p]
  ring

theorem row_length (m : ℕ) : (row u q (Fusion.v m)).length = m+1 := by
  have h := row_tr u q _ (Fusion.nonneg m) 0
  rw [tr_zero, Nat.cast_zero, c_zero, c_zero, Fusion.rank_eq] at h
  exact_mod_cast h

/-- b is the total scalar applied to each normalized eigenvalue. -/
theorem sym_rep (b : ℂ) (m : ℕ) :
    represents (scale b (sym u m)) b (fun j => p (c x j) m) := by
  intro n _
  rw [tr_scale, sym_tr]

theorem row_rep (b : ℂ) (m : ℕ) :
    represents (scale b (row u q (Fusion.v m))) b
      (fun j => Fusion.eval (Fusion.v m) (c x j) (c z j)) := by
  intro n _
  rw [tr_scale, row_tr _ _ _ (Fusion.nonneg m)]

/-- The coefficient test for actual eigenvalue lists. -/
theorem local_euler (ha : x = z ∨ paired x z) {b : ℂ} (hb : b ≠ 0) (m : ℕ) :
    (∀ i ≤ count m, (poly (scale b (sym u m))).coeff i =
      (poly (scale b (row u q (Fusion.v m)))).coeff i) ↔
    poly (scale b (sym u m)) = poly (scale b (row u q (Fusion.v m))) :=
  candidate_euler m ha hb (sym_rep u b m) (row_rep u q b m)

/-- Full polynomial equality is precisely agreement of the characters at
every positive power, without any condition on x and z. -/
theorem euler_iff {b : ℂ} (hb : b ≠ 0) (m : ℕ) :
    poly (scale b (sym u m)) = poly (scale b (row u q (Fusion.v m))) ↔
      agrees (Fusion.v m) m x z := by
  constructor
  · intro h j hj
    exact (coeff_iff hb (sym_rep u b m) (row_rep u q b m) j.toNat).mp
      (fun i _ => by rw [h]) j hj (by omega)
  · exact poly_eq (sym_rep u b m) (row_rep u q b m)

end Isolated.Parameter
