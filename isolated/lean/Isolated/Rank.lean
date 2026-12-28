import Isolated.Hermite
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Div

/-!
# Rank saturation and extension of the diagonal moments

This isolates the analytic inequality in the proof of Proposition 4.2.
The index filter represents approach to the pole from the right. The means
are real linear maps, required to be positive on nonnegative polynomials
only up to the degree actually used. Their values above that cutoff are
irrelevant. No convergence of higher moments is assumed.

The input limit is the pairing with the rank-weighted row, after the
off-diagonal contribution has vanished. Establishing these hypotheses for
automorphic representations is outside this module.
-/

noncomputable section

open Filter Polynomial
open scoped Topology

namespace Isolated.Rank

open Isolated.Hermite

variable {ι : Type*} {F : Filter ι} {L : ι → ℝ[X] →ₗ[ℝ] ℝ}

/-- The diagonal quadrature, whose total mass is 3/5. -/
def quad (f : ℝ[X]) : ℝ := f.eval 0 / 4 + f.eval 1 / 3 + f.eval 4 / 60

/-- The asserted limits for polynomial tests through degree n. -/
def Moments (F : Filter ι) (L : ι → ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) : Prop :=
  ∀ f : ℝ[X], f.natDegree ≤ n → Tendsto (fun s => L s f) F (𝓝 (quad f))

/-- Truncated positivity on the whole half-line, with no temperedness cutoff. -/
def Positive (L : ι → ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) : Prop :=
  ∀ s (f : ℝ[X]), f.natDegree ≤ n → (∀ t : ℝ, 0 ≤ t → 0 ≤ f.eval t) → 0 ≤ L s f

/-- Error weight with double zeros at 1 and 4. -/
def W : ℝ[X] := X * (X - C 1)^2 * (X - C 4)^2

theorem W_monic : W.Monic :=
  (monic_X.mul ((monic_X_sub_C 1).pow 2)).mul ((monic_X_sub_C 4).pow 2)

theorem W_degree : W.natDegree = 5 := by
  rw [W, (monic_X.mul ((monic_X_sub_C (1 : ℝ)).pow 2)).natDegree_mul
          ((monic_X_sub_C 4).pow 2),
      monic_X.natDegree_mul ((monic_X_sub_C 1).pow 2),
      (monic_X_sub_C (1 : ℝ)).natDegree_pow, (monic_X_sub_C (4 : ℝ)).natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X]

theorem W_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ W.eval t := by
  simp only [W, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  positivity

/-- Diagonal contribution of one degree to the pairing. -/
def test (e k : ℕ) : ℝ[X] := (5 * (2:ℝ)^e) • (X * (X - 1) * Q e k)

/-- Its low-degree part. -/
def base (e k : ℕ) : ℝ[X] := (5 * (2:ℝ)^e) • (X * (X - 1) * J e k)

theorem test_split (e k : ℕ) :
    test e k = base e k + (5 * (2:ℝ)^e) • (W * H e k) := by
  rw [test, base, ← smul_add, W, decomp]
  congr 1
  simp only [map_one, map_ofNat]
  ring

theorem base_degree (e k : ℕ) : (base e k).natDegree ≤ 4 := by
  refine (natDegree_smul_le _ _).trans (natDegree_mul_le.trans
    (Nat.add_le_add ?_ (J_degree e k)))
  apply natDegree_mul_le.trans
  simpa using Nat.add_le_add (show (X : ℝ[X]).natDegree ≤ 1 by simp)
    (show (X - 1 : ℝ[X]).natDegree ≤ 1 by
      simpa using natDegree_X_sub_C_le (1 : ℝ))

theorem base_quad (e k : ℕ) (he : e ≤ 1) :
    quad (base e k) = ((2*k + e + 1 : ℕ) : ℝ) := by
  rw [← J_rank e k he]
  simp only [quad, base, eval_smul, eval_mul, eval_X, eval_sub, eval_one, smul_eq_mul]
  ring

theorem error_nonneg (e k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (W * H e k).eval t := by
  by_cases hk : 3 ≤ k
  · rw [eval_mul]
    exact mul_nonneg (W_nonneg t ht) (zero_le_one.trans (H_lower e k hk t ht))
  · simp [H_zero e k (by omega)]

theorem error_degree (e k K : ℕ) (hk : k ≤ K) :
    (W * H e k).natDegree ≤ K + 2 := by
  by_cases h : 3 ≤ k
  · apply natDegree_mul_le.trans
    rw [W_degree, H_degree e k h]
    omega
  · simp [H_zero e k (by omega)]

/-- Rank and pairing of a finite positive combination of degrees. -/
def total (e : ℕ) (S : Finset ℕ) (d : ℕ → ℝ) : ℝ :=
  ∑ k ∈ S, d k * ((2*k + e + 1 : ℕ) : ℝ)

def pairing (e : ℕ) (S : Finset ℕ) (d : ℕ → ℝ) (L : ι → ℝ[X] →ₗ[ℝ] ℝ) (s : ι) : ℝ :=
  ∑ k ∈ S, d k * L s (test e k)

/-- The upper rank bound must be sharp. Each positive summand has vanishing
weighted remainder separately. The degrees in S need not be consecutive. -/
theorem saturation [F.NeBot] {e K : ℕ} (he : e ≤ 1) {S : Finset ℕ} {d : ℕ → ℝ}
    (hK : ∀ k ∈ S, k ≤ K) (hd : ∀ k ∈ S, 0 < d k)
    (pos : Positive L (K + 2)) (low : Moments F L 4)
    {r : ℝ} (lim : Tendsto (pairing e S d L) F (𝓝 r)) (bound : r ≤ total e S d) :
    r = total e S d ∧
    ∀ k ∈ S, Tendsto (fun s => L s (W * H e k)) F (𝓝 0) := by
  let b := fun s => ∑ k ∈ S, d k * L s (base e k)
  let a := fun k => d k * (5 * (2:ℝ)^e)
  let err := fun s k => a k * L s (W * H e k)
  have blim : Tendsto b F (𝓝 (total e S d)) := by
    refine tendsto_finset_sum S (fun k _ => ?_)
    have hl := low _ (base_degree e k)
    rw [base_quad e k he] at hl
    exact hl.const_mul (d k)
  have apos (k : ℕ) (hk : k ∈ S) : 0 < a k :=
    mul_pos (hd k hk) (by positivity)
  have nonneg (s : ι) (k : ℕ) (hk : k ∈ S) : 0 ≤ err s k :=
    mul_nonneg (apos k hk).le
      (pos s _ (error_degree e k K (hK k hk)) (error_nonneg e k))
  have gap (s : ι) : pairing e S d L s - b s = ∑ k ∈ S, err s k := by
    unfold pairing b
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [test_split, map_add, map_smul, smul_eq_mul]
    dsimp [err, a]
    ring
  have eq : r = total e S d := by
    refine le_antisymm bound (le_of_tendsto_of_tendsto' blim lim fun s => ?_)
    exact sub_nonneg.mp ((gap s).symm ▸ Finset.sum_nonneg (nonneg s))
  refine ⟨eq, fun k hk => ?_⟩
  have gl := lim.sub blim
  rw [eq, sub_self] at gl
  have el : Tendsto (fun s => err s k) F (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds gl
      (fun s => nonneg s k hk) (fun s => ?_)
    rw [gap]
    exact Finset.single_le_sum (nonneg s) hk
  simpa [err, ← mul_assoc, (apos k hk).ne'] using el.const_mul (a k)⁻¹

/-- Compare any lower-degree polynomial with a strictly positive one.
At infinity use the degree comparison. On a compact interval the
numerator is bounded and the denominator is at least one. -/
theorem dominate {f g : ℝ[X]} (hd : f.natDegree ≤ g.natDegree)
    (hg : ∀ t : ℝ, 0 ≤ t → 1 ≤ g.eval t) :
    ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → |f.eval t| ≤ B * g.eval t := by
  have gn : g ≠ 0 := by
    intro hg0
    have h := hg 0 le_rfl
    rw [hg0, eval_zero] at h
    exact not_le.mpr zero_lt_one h
  have hdeg : f.degree ≤ g.degree := by
    rw [degree_eq_natDegree gn]
    exact natDegree_le_iff_degree_le.mp hd
  obtain ⟨A, hA, h⟩ := (f.isBigO_of_degree_le g hdeg).exists_pos
  obtain ⟨u, hu⟩ := eventually_atTop.1 h.bound
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := 0) (b := u)).bddAbove_image
    f.continuous.abs.continuousOn
  refine ⟨max A D, fun t ht => ?_⟩
  have hg1 := hg t ht
  have hg0 := le_trans zero_le_one hg1
  rcases le_total u t with hut | htu
  · have hft := hu t hut
    simp only [Real.norm_eq_abs, abs_of_nonneg hg0] at hft
    exact hft.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg0)
  · have hf : |f.eval t| ≤ D := hD ⟨t, ⟨ht,htu⟩, rfl⟩
    exact (hf.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right (hA.le.trans (le_max_left _ _)) hg1)

theorem Positive.mono {n : ℕ} (h : Positive L n) (s : ι) {f g : ℝ[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (le : ∀ t : ℝ, 0 ≤ t → f.eval t ≤ g.eval t) : L s f ≤ L s g := by
  apply sub_nonneg.mp
  rw [← map_sub]
  refine h s _ ((natDegree_sub_le _ _).trans (max_le hg hf)) ?_
  intro t ht
  rw [eval_sub]
  exact sub_nonneg.mpr (le t ht)

/-- Transfer the vanishing estimate to a different quotient of bounded degree. -/
theorem squeeze_weighted {K e : ℕ} (hK : 3 ≤ K)
    (pos : Positive L (K + 2))
    (van : Tendsto (fun s => L s (W * H e K)) F (𝓝 0))
    {q : ℝ[X]} (hq : q.natDegree ≤ K - 3) :
    Tendsto (fun s => L s (W * q)) F (𝓝 0) := by
  have cmp : q.natDegree ≤ (H e K).natDegree := by rwa [H_degree e K hK]
  obtain ⟨B,hB⟩ := dominate cmp (H_lower e K hK)
  let g := B • (W * H e K)
  have gd : g.natDegree ≤ K + 2 :=
    (natDegree_smul_le _ _).trans (error_degree e K K le_rfl)
  have qd : (W * q).natDegree ≤ K + 2 := by
    refine natDegree_mul_le.trans ?_
    rw [W_degree]
    omega
  have ge (t : ℝ) (ht : 0 ≤ t) : |(W * q).eval t| ≤ g.eval t := by
    simp only [g, eval_smul, smul_eq_mul, eval_mul, abs_mul, abs_of_nonneg (W_nonneg t ht)]
    rw [mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (hB t ht) (W_nonneg t ht)
  have gl : Tendsto (fun s => L s g) F (𝓝 0) := by
    simpa [g, smul_eq_mul] using van.const_mul B
  have nl : Tendsto (fun s => L s (-g)) F (𝓝 0) := by
    simpa using gl.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le nl gl
    (fun s => pos.mono s (natDegree_neg_le_of_le gd) qd ?_)
    (fun s => pos.mono s qd gd ?_)
  · intro t ht
    rw [eval_neg]
    exact (abs_le.mp (ge t ht)).1
  · intro t ht
    exact (abs_le.mp (ge t ht)).2

theorem quad_rem (f : ℝ[X]) : quad (f %ₘ W) = quad f := by
  rw [modByMonic_eq_sub_mul_div f W_monic]
  simp only [quad, eval_sub, eval_mul, W, eval_pow, eval_X, eval_C]
  ring

/-- Long division by the degree-five weight extends the low moments. -/
theorem extend {K e : ℕ} (pos : Positive L (K + 2)) (low : Moments F L 4)
    (van : Tendsto (fun s => L s (W * H e K)) F (𝓝 0)) :
    Moments F L (K + 2) := by
  intro f hf
  by_cases hK : 3 ≤ K
  · have hW : W ≠ 1 := by
      intro h
      have hw := W_degree
      simp [h] at hw
    have hr := natDegree_modByMonic_lt f W_monic hW
    rw [W_degree] at hr
    have hl := low (f %ₘ W) (by omega)
    rw [quad_rem] at hl
    have hq : (f /ₘ W).natDegree ≤ K - 3 := by
      rw [natDegree_divByMonic f W_monic, W_degree]
      omega
    simpa only [← map_add, modByMonic_add_div f W_monic, add_zero] using
      hl.add (squeeze_weighted hK pos van hq)
  · exact low f (by omega)

/-- Rank saturation and the full diagonal moment conclusion of the forcing
argument for an arbitrary finite sum of common parity and largest index K. -/
theorem force [F.NeBot] {e K : ℕ} (he : e ≤ 1) {S : Finset ℕ} {d : ℕ → ℝ}
    (mem : K ∈ S) (hK : ∀ k ∈ S, k ≤ K) (hd : ∀ k ∈ S, 0 < d k)
    (pos : Positive L (K + 2)) (low : Moments F L 4)
    {r : ℝ} (lim : Tendsto (pairing e S d L) F (𝓝 r)) (bound : r ≤ total e S d) :
    r = total e S d ∧ Moments F L (K + 2) := by
  obtain ⟨eq,van⟩ := saturation he hK hd pos low lim bound
  exact ⟨eq, extend pos low (van K mem)⟩


/-! ## Connections to the character calculation -/

private def rule : ℝ[X] →ₗ[ℝ] ℝ where
  toFun := quad
  map_add' f g := by simp only [quad, eval_add]; ring
  map_smul' a f := by simp only [quad, eval_smul, RingHom.id_apply, smul_eq_mul]; ring

/-- It suffices to check the individual power moments. -/
theorem of_monomials {n : ℕ}
    (h : ∀ j ≤ n, Tendsto (fun s => L s (X ^ j)) F (𝓝 (quad (X ^ j)))) :
    Moments F L n := by
  intro f hf
  change Tendsto _ _ (𝓝 (rule f))
  rw [f.as_sum_range_C_mul_X_pow]
  simp only [← smul_eq_C_mul, map_sum, map_smul, smul_eq_mul]
  refine tendsto_finset_sum _ (fun j hj => ?_)
  exact (h j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hf)).const_mul _

/-- Exactly the five low diagonal moments (3,2,3,7,23)/5 are needed. -/
theorem of_five
    (h0 : Tendsto (fun s => L s 1) F (𝓝 (3/5)))
    (h1 : Tendsto (fun s => L s X) F (𝓝 (2/5)))
    (h2 : Tendsto (fun s => L s (X^2)) F (𝓝 (3/5)))
    (h3 : Tendsto (fun s => L s (X^3)) F (𝓝 (7/5)))
    (h4 : Tendsto (fun s => L s (X^4)) F (𝓝 (23/5))) :
    Moments F L 4 := by
  apply of_monomials
  intro j hj
  interval_cases j
  · norm_num [quad]; exact h0
  · norm_num [quad]; exact h1
  · norm_num [quad]; exact h2
  · norm_num [quad]; exact h3
  · norm_num [quad]; exact h4

/-- Traces of the rank-weighted row, in the two parities. -/
def row (e : ℕ) (x z : ℝ) : ℝ :=
  if e = 0 then
    1 + 3 * (x^2 - 1) + 3 * (z^2 - 1) + 5 * (x^4 - 3*x^2 + 1) + 4 * (x*z)
  else
    2*x + 2*z + 4*x*(x^2 - 2) + 6*x*(z^2 - 1)

theorem row_off (e : ℕ) {x z : ℝ} (h : x*z = -1) (hs : x^2 + z^2 = 3) :
    row e x z = 0 := by
  unfold row
  split
  · linear_combination (5*x^2+3) * hs + (4 - 5*(x*z-1)) * h
  · linear_combination 4*x * hs + 2*z * h

theorem row_diag (e k : ℕ) (he : e ≤ 1) (x : ℝ) :
    p x (2*k+e) * row e x x = (test e k).eval (x^2) := by
  rw [trace_eq _ _ _ he]
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;>
    norm_num [row, test, eval_smul] <;> ring

/-- Given the two off-diagonal masses and the analytic interpretation of
the pairing as multiplicity m, the rank bound determines m uniquely. The
diagonal test polynomial b has degree at most two: in odd parity it
already includes the extra factor t from the product of odd traces. -/
theorem multiplicity [F.NeBot] {e K : ℕ} (he : e ≤ 1) {S : Finset ℕ} {d : ℕ → ℝ}
    (mem : K ∈ S) (hK : ∀ k ∈ S, k ≤ K) (hd : ∀ k ∈ S, 0 < d k)
    (pos : Positive L (K + 2)) (low : Moments F L 4)
    {r : ℝ} (lim : Tendsto (pairing e S d L) F (𝓝 r)) (bound : r ≤ total e S d)
    {b : ℝ[X]} (hb : b.natDegree ≤ 2)
    {u v : ι → ℝ} (hu : Tendsto u F (𝓝 (1/5))) (hv : Tendsto v F (𝓝 (1/5)))
    {A B m : ℝ}
    (pair : Tendsto (fun s => L s ((∑ k ∈ S, d k • Q e k) * b) + u s * A + v s * B)
      F (𝓝 m)) :
    m = quad ((∑ k ∈ S, d k • Q e k) * b) + A/5 + B/5 := by
  have moments := (force he mem hK hd pos low lim bound).2
  have deg : (∑ k ∈ S, d k • Q e k).natDegree ≤ K := by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (natDegree_smul_le _ _).trans ((Q_spec e k).2.trans_le (hK k hk))
  have lm := moments _ (natDegree_mul_le.trans (Nat.add_le_add deg hb))
  exact (tendsto_nhds_unique pair ((lm.add (hu.mul_const A)).add (hv.mul_const B))).trans
    (by ring)

end Isolated.Rank
