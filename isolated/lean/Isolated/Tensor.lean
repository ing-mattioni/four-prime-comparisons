import Isolated.Euler

/-! # Direct sums, tensor products and scaling of local parameters

All identities include power zero. That power records rank even if some
of the eigenvalues vanish. -/

noncomputable section
namespace Isolated.Parameter
open Euler

def scale (b : ℂ) (l : List ℂ) := l.map (fun a => b*a)

def tensor (l r : List ℂ) := l.flatMap (fun a => scale a r)

def copies (k : ℤ) (l : List ℂ) := (List.replicate k.toNat l).flatten

theorem tr_zero (l : List ℂ) : tr l 0 = (l.length : ℂ) := by
  induction l with
  | nil => simp [tr]
  | cons a l ih => simp [tr, ih, add_comm]

theorem tr_append (l r : List ℂ) (n : ℕ) : tr (l ++ r) n = tr l n + tr r n := by
  induction l with
  | nil => simp [tr]
  | cons a l ih => simp only [List.cons_append, tr, ih, add_assoc]

theorem tr_scale (b : ℂ) (l : List ℂ) (n : ℕ) : tr (scale b l) n = b^n * tr l n := by
  unfold scale
  induction l with
  | nil => simp [tr]
  | cons a l ih => simp only [List.map_cons, tr, ih, mul_pow, mul_add]

theorem tr_tensor (l r : List ℂ) (n : ℕ) : tr (tensor l r) n = tr l n * tr r n := by
  unfold tensor
  induction l with
  | nil => simp [tr]
  | cons a l ih => simp only [List.flatMap_cons, tr_append, tr_scale, tr, ih, add_mul]

theorem tr_copies {k : ℤ} (hk : 0 ≤ k) (l : List ℂ) (n : ℕ) :
    tr (copies k l) n = (k:ℂ) * tr l n := by
  have aux (i : ℕ) : tr (List.replicate i l).flatten n = (i:ℂ) * tr l n := by
    induction i with
    | zero => simp [tr]
    | succ i ih =>
      rw [List.replicate_succ, List.flatten_cons, tr_append, ih]
      push_cast
      ring
  rw [copies, aux]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg hk

end Isolated.Parameter
