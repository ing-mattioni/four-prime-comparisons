import Isolated.Basic
import Isolated.Fusion
import Isolated.Rank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Recovering the nine coefficients by character pairings

All arithmetic is real and exact. The nine points come with the sizes
of the conjugacy classes in the binary icosahedral table. This file
checks the orthogonality identity and its consequences, without using
the representation theory of the group as an axiom.
-/

noncomputable section

namespace Isolated

/-- Character polynomials in the order 1, D, A, C, U, M, B, D′, A′. -/
def row (x z : ℝ) : Fin 9 → ℝ :=
  ![1, x, x^2-1, x*(x^2-2), x^4-3*x^2+1, x*(z^2-1), x*z, z, z^2-1]

namespace Orthogonal

def phi : ℝ := (1 + Real.sqrt 5)/2

theorem phi_sq : phi^2 = phi + 1 := by
  unfold phi
  linear_combination 1/4 * Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)

/-- A finite real character pairing on the nine trace pairs. -/
def pairing (f g : ℝ → ℝ → ℝ) : ℝ :=
  (f 2 2 * g 2 2 + f (-2) (-2) * g (-2) (-2)
    + 30 * f 0 0 * g 0 0
    + 20 * (f 1 1 * g 1 1 + f (-1) (-1) * g (-1) (-1))
    + 12 * (f phi (1-phi) * g phi (1-phi)
      + f (-phi) (-(1-phi)) * g (-phi) (-(1-phi))
      + f (1-phi) phi * g (1-phi) phi
      + f (-(1-phi)) (-phi) * g (-(1-phi)) (-phi))) / 120

def expand (d : Fin 9 → ℝ) (x z : ℝ) : ℝ := ∑ i, d i * row x z i

theorem expand_eq (d : Fin 9 → ℝ) (x z : ℝ) :
    expand d x z = d 0 + d 1*x + d 2*(x^2-1) + d 3*(x*(x^2-2)) + d 4*(x^4-3*x^2+1) +
      d 5*(x*(z^2-1)) + d 6*(x*z) + d 7*z + d 8*(z^2-1) := by
  simp [expand, Fin.sum_univ_succ, row]
  ring

/-- A table row at either conjugate golden root, with either sign. -/
private theorem off (x z s : ℝ) (hs : s^2=1) (ha : x+z=1) (hp : x*z = -1) :
    row (s*x) (s*z) = ![1,s*x,x,s,0,-s,-1,s*z,z] := by
  have hx : x^2=x+1 := by linear_combination x*ha - hp
  have hz : z^2=z+1 := by linear_combination z*ha - hp
  have h2 : (s*x)^2=x+1 := by rw [mul_pow, hs, one_mul, hx]
  have h2' : (s*z)^2=z+1 := by rw [mul_pow, hs, one_mul, hz]
  have h3 : s*x*((s*x)^2-2) = s := by rw [h2]; linear_combination s*hx
  have h4 : (s*x)^4-3*(s*x)^2+1 = 0 := by
    rw [show (s*x)^4=((s*x)^2)^2 by ring,h2]
    linear_combination hx
  have h5 : s*x*((s*z)^2-1) = -s := by rw [h2']; linear_combination s*hp
  have h6 : s*x*(s*z) = -1 := by rw [show s*x*(s*z) = s^2*(x*z) by ring, hs, hp]; ring
  unfold row
  rw [h3,h4,h5,h6,h2,h2',add_sub_cancel_right,add_sub_cancel_right]

private theorem table :
    row phi (1-phi) = ![1,phi,phi,1,0,-1,-1,1-phi,1-phi] ∧
    row (-phi) (-(1-phi)) = ![1,-phi,phi,-1,0,1,-1,-(1-phi),1-phi] ∧
    row (1-phi) phi = ![1,1-phi,1-phi,1,0,-1,-1,phi,phi] ∧
    row (-(1-phi)) (-phi) = ![1,-(1-phi),1-phi,-1,0,1,-1,-phi,phi] := by
  have hp : phi*(1-phi) = -1 := by linear_combination -phi_sq
  have hp' : (1-phi)*phi = -1 := by rw [mul_comm, hp]
  exact ⟨by simpa using off phi (1-phi) 1 (by norm_num) (by ring) hp,
    by simpa using off phi (1-phi) (-1) (by norm_num) (by ring) hp,
    by simpa using off (1-phi) phi 1 (by norm_num) (by ring) hp',
    by simpa using off (1-phi) phi (-1) (by norm_num) (by ring) hp'⟩

/-- The j-th character polynomial. -/
def char (j : Fin 9) (x z : ℝ) : ℝ := row x z j

set_option maxHeartbeats 6000000 in
theorem recover_expand (d : Fin 9 → ℝ) (i : Fin 9) :
    pairing (expand d) (char i) = d i := by
  obtain ⟨ha,hb,hc,hd⟩ := table
  simp only [pairing, expand, char, ha, hb, hc, hd, Fin.sum_univ_succ]
  simp only [row, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num
  revert i
  simp only [Fin.forall_iff_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    IsEmpty.forall_iff, and_true]
  repeat' apply And.intro
  all_goals norm_num; ring_nf <;> simp only [phi_sq] <;> ring

/-- All 81 inner products, including the opposite-parity ones. -/
theorem orthonormal (i j : Fin 9) :
    pairing (char i) (char j) = if i = j then 1 else 0 := by
  let d : Fin 9 → ℝ := fun k => if i = k then 1 else 0
  have he : expand d = char i := by
    funext x z
    simp [expand, d, char]
  rw [← he]
  exact recover_expand d j

/-- The diagonal nodes of orders 1, 2 and 3, and the paired order-five nodes. -/
def Node (x z : ℝ) : Prop :=
  (x=z ∧ (x^2=0 ∨ x^2=1 ∨ x^2=4)) ∨ (x*z = -1 ∧ x^2+z^2=3)

theorem congr_left {f g : ℝ → ℝ → ℝ}
    (h : ∀ x z, Node x z → f x z = g x z) (u : ℝ → ℝ → ℝ) :
    pairing f u = pairing g u := by
  have a : Node phi (1-phi) :=
    .inr ⟨by linear_combination -phi_sq, by linear_combination 2*phi_sq⟩
  have flip : ∀ {x z}, Node x z → Node z x := by
    rintro x z (⟨rfl,hx⟩|⟨hx,hz⟩)
    · exact .inl ⟨rfl,hx⟩
    · exact .inr ⟨by rw [mul_comm,hx], by rw [add_comm,hz]⟩
  have neg : ∀ {x z}, Node x z → Node (-x) (-z) := by
    intro x z hx
    simpa [Node] using hx
  unfold pairing
  rw [h 2 2 (by norm_num [Node]), h (-2) (-2) (by norm_num [Node]),
      h 0 0 (by norm_num [Node]), h 1 1 (by norm_num [Node]), h (-1) (-1) (by norm_num [Node]),
      h _ _ a, h _ _ (neg a), h _ _ (flip a), h _ _ (neg (flip a))]

/-- Equality only on the nine nodes suffices to obtain every coefficient. -/
theorem recover {f : ℝ → ℝ → ℝ} {d : Fin 9 → ℝ}
    (h : ∀ x z, Node x z → f x z = expand d x z) (i : Fin 9) :
    pairing f (char i) = d i :=
  (congr_left h (char i)).trans (recover_expand d i)

/-- The expansion on the table is unique, even over the reals. -/
theorem unique {d e : Fin 9 → ℝ}
    (h : ∀ x z, Node x z → expand d x z = expand e x z) : d = e := by
  funext i
  exact (recover_expand d i).symm.trans (recover h i)

/-- Embed the integer McKay vector into the space of real coefficients. -/
def coeff (v : Fusion.Vec) : Fin 9 → ℝ :=
  ![v.v0, v.v1, v.v2, v.v3, v.v4, v.v5, v.v6, v.v7, v.v8]

theorem expand_coeff (v : Fusion.Vec) (x z : ℝ) :
    expand (coeff v) x z = Fusion.eval v x z := by
  rw [expand_eq]
  rfl

/-- In every degree, the character pairing recovers the actual entries of the
integral candidate constructed by the affine E₈ recurrence. -/
theorem fusion_pairing (m : ℕ) (i : Fin 9) :
    pairing (fun x _ => p x m) (char i) = coeff (Fusion.v m) i := by
  apply recover
  intro x z h
  rw [expand_coeff, Fusion.table m x z h]

theorem fusion_unique (m : ℕ) {d : Fin 9 → ℝ}
    (h : ∀ x z, Node x z → p x m = expand d x z) : d = coeff (Fusion.v m) := by
  funext i
  exact (recover (f := fun x _ => p x m) h i).symm.trans (fusion_pairing m i)


open Polynomial Hermite Filter
open scoped Topology

/-- After multiplication by the parity factor, the diagonal test for a row
character becomes a polynomial of degree at most two in the squared trace. -/
def testPoly : Fin 9 → ℝ[X] :=
  ![1, X, X-1, X*(X-2), X^2-3*X+1, X*(X-1), X, X, X-1]

theorem test_degree (i : Fin 9) : (testPoly i).natDegree ≤ 2 := by
  revert i
  simp only [testPoly, Fin.forall_iff_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    IsEmpty.forall_iff, and_true]
  repeat' apply And.intro
  all_goals compute_degree!

private theorem test_diag (i : Fin 9) (x : ℝ) :
    x^(i.val%2)*char i x x = (testPoly i).eval (x^2) := by
  revert i
  simp only [testPoly, char, row, Fin.forall_iff_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, Fin.val_succ, Fin.val_zero]
  norm_num
  repeat' apply And.intro
  all_goals ring

private theorem signs (i : Fin 9) (x z : ℝ) :
    char i (-x) (-z) = (-1:ℝ)^(i.val%2)*char i x z := by
  revert i
  simp only [char, row, Fin.forall_iff_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, Fin.val_succ, Fin.val_zero]
  norm_num
  all_goals ring

/-- Contribution of one off-diagonal atom, before multiplying by its mass. -/
def contribution (m : ℕ) (i : Fin 9) (x z : ℝ) := p x m * char i x z

theorem coeff_formula (e k : ℕ) (i : Fin 9) (hi : i.val%2 = e) :
    coeff (Fusion.v (2*k+e)) i = Rank.quad (Q e k * testPoly i)
      + contribution (2*k+e) i phi (1-phi)/5 + contribution (2*k+e) i (1-phi) phi/5 := by
  have he : e ≤ 1 := by omega
  have diag (x : ℝ) :
      p x (2*k+e) * char i x x = (Q e k * testPoly i).eval (x^2) := by
    rw [eval_mul, ← test_diag, hi, trace_eq _ _ _ he]
    ring
  have offdiag (x z : ℝ) :
      p (-x) (2*k+e) * char i (-x) (-z) = p x (2*k+e) * char i x z := by
    rw [signs, hi, trace_eq _ _ _ he, trace_eq x _ _ he, neg_sq]
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> norm_num
  rw [← fusion_pairing]
  unfold pairing contribution Rank.quad
  rw [offdiag phi, offdiag (1-phi), mul_assoc (30:ℝ), diag 0, diag 1, diag (-1), diag 2, diag (-2)]
  norm_num
  ring

/-- Rank saturation and two atom limits force each same-parity multiplicity
to equal the corresponding affine E₈ integer. No character value of the
proposed lift is assumed to agree at the nine nodes. -/
theorem forced_coeff {ι : Type*} {F : Filter ι} [F.NeBot] {L : ι → ℝ[X] →ₗ[ℝ] ℝ}
    {e k : ℕ} (i : Fin 9) (hi : i.val%2 = e)
    (pos : Rank.Positive L (k+2)) (low : Rank.Moments F L 4)
    {r : ℝ} (lim : Tendsto (fun s => L s (Rank.test e k)) F (𝓝 r))
    (cap : r ≤ ((2*k+e+1 : ℕ):ℝ))
    {u v : ι → ℝ} (hu : Tendsto u F (𝓝 (1/5))) (hv : Tendsto v F (𝓝 (1/5)))
    {m : ℝ} (pair : Tendsto (fun s => L s (Q e k * testPoly i)
      + u s * contribution (2*k+e) i phi (1-phi)
      + v s * contribution (2*k+e) i (1-phi) phi) F (𝓝 m)) :
    m = coeff (Fusion.v (2*k+e)) i := by
  have hlim : Tendsto (Rank.pairing e {k} (fun _ => 1) L) F (𝓝 r) := by
    unfold Rank.pairing
    simpa [Rank.pairing] using lim
  have hm := (Rank.force (e:=e) (by omega) (Finset.mem_singleton_self k)
    (by simp) (by simp : ∀ j ∈ ({k} : Finset ℕ), 0 < (fun _ => (1:ℝ)) j)
    pos low hlim (by simpa [Rank.total] using cap)).2
  have hd : (Q e k * testPoly i).natDegree ≤ k+2 :=
    natDegree_mul_le.trans (Nat.add_le_add (Q_spec e k).2.le (test_degree i))
  have hl := hm _ hd
  rw [coeff_formula _ _ _ hi]
  exact (tendsto_nhds_unique pair ((hl.add (hu.mul_const _)).add (hv.mul_const _))).trans
    (by ring)

end Orthogonal
end Isolated
