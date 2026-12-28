import Isolated.Candidate
import Isolated.Masses

/-!
# From a rank inequality to the trichotomy

The interface below states separately which analytic and automorphic facts
must be supplied. A rank-saturating lift only has to lie in the appropriate
low degree row. Its multiplicities and its values at the interpolation nodes
are not input. Three test polynomials recover the diagonal values.
-/
noncomputable section
namespace Isolated.Bridge
open Filter Polynomial Hermite
open scoped Topology

/-- On the diagonal, the even row is quadratic in t. After removal of x,
the odd row is linear. -/
def shape (e : ℕ) (a b d : ℝ) : ℝ[X] :=
  C a + C b * X + if e = 0 then C d * X^2 else 0

theorem shape_degree (e : ℕ) (a b d : ℝ) : (shape e a b d).natDegree ≤ 2 := by
  unfold shape
  split <;> compute_degree!

def RightParity (e : ℕ) (w : Fusion.Vec) : Prop :=
  (e = 0 → w.v1=0 ∧ w.v3=0 ∧ w.v5=0 ∧ w.v7=0) ∧
  (e = 1 → w.v0=0 ∧ w.v2=0 ∧ w.v4=0 ∧ w.v6=0 ∧ w.v8=0)

theorem row_shape {e : ℕ} (he : e ≤ 1) (w : Fusion.Vec) (hw : RightParity e w) :
    ∃ a b d : ℝ, ∀ y : ℝ, Fusion.eval w y y = y^e * (shape e a b d).eval (y^2) := by
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · have hh := hw.1 rfl
    refine ⟨(w.v0:ℝ)-w.v2-w.v8+w.v4, (w.v2:ℝ)+w.v8+w.v6-3*w.v4, w.v4, ?_⟩
    intro y
    simp [Fusion.eval,shape,hh]; ring
  · have hh := hw.2 rfl
    refine ⟨(w.v1:ℝ)+w.v7-2*w.v3-w.v5, (w.v3:ℝ)+w.v5, 0, ?_⟩
    intro y
    simp [Fusion.eval,shape,hh]; ring

/-- Lagrange tests against the discrepancy force its node values. -/
private theorem interpolate {e k : ℕ} (he : e ≤ 1) (a b d : ℝ)
    (h : ∀ f : ℝ[X], f.natDegree ≤ 2 → (e = 1 → f.eval 0 = 0) →
      Rank.quad ((Q e k - shape e a b d)*f) = 0) (y : ℝ) :
    y^e * (shape e a b d).eval (y^2) = cand y (2*k+e) := by
  have h1 := h (X*(X-4)) (by compute_degree!) (by simp)
  have h4 := h (X*(X-1)) (by compute_degree!) (by simp)
  norm_num [Rank.quad] at h1 h4
  have one : (shape e a b d).eval 1 = p 1 (2*k+e) := by
    rw [trace_eq _ _ _ he, one_pow, one_pow, one_mul]
    linarith
  have four : (2:ℝ)^e * (shape e a b d).eval 4 = ((2*k+e:ℕ):ℝ)+1 := by
    rw [← p_two, trace_eq _ _ _ he, show (2:ℝ)^2=4 by norm_num]
    congr 1; linarith
  unfold cand interp
  rw [show (2*k+e)%2 = e by omega, ← one, ← four]
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · have h0 := h ((X-1)*(X-4)) (by compute_degree!) (by simp)
    norm_num [Rank.quad] at h0
    have zero : p 0 (2*k+0) = (shape 0 a b d).eval 0 := by
      rw [trace_eq _ _ _ (by decide : 0 ≤ 1), pow_zero, one_mul, _root_.zero_pow (by decide : 2 ≠ 0)]
      linarith
    rw [zero]; norm_num [shape]; ring
  · norm_num [shape]; left; ring

variable {V : Type*} {x z : V → ℝ}

/-- The diagonal means ignore any polynomial test that vanishes on the
normalized squared traces of all powers outside finitely many places. -/
def Respects (x z : V → ℝ) (L : ℕ → ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) : Prop :=
  ∀ f : ℝ[X], f.natDegree ≤ n →
    (∀ᶠ u in cofinite, x u = z u → ∀ r : ℤ, 1 ≤ r → f.eval ((c (x u) r)^2) = 0) →
      Tendsto (fun s => L s f) atTop (𝓝 0)

/-- If a saturated row fits, the extended moments force the entire
diagonal polynomial. The support at a real place need not be tempered. -/
theorem rigidity {k e : ℕ} (he : e ≤ 1) (hk : 2 ≤ k)
    {L : ℕ → ℝ[X] →ₗ[ℝ] ℝ} (supp : Respects x z L (k+2))
    (mom : Rank.Moments atTop L (k+2))
    (w : Fusion.Vec) (hw : RightParity e w)
    (fit : ∀ᶠ u in cofinite, x u = z u → agrees w (2*k+e) (x u) (x u)) :
    ∀ y, Fusion.eval w y y = cand y (2*k+e) := by
  obtain ⟨a,b,d,hw'⟩ := row_shape he w hw
  intro y
  rw [hw']
  refine interpolate he a b d ?_ y
  intro f hf hf0
  have hd : ((Q e k - shape e a b d)*f).natDegree ≤ k+2 :=
    natDegree_mul_le.trans (Nat.add_le_add (natDegree_sub_le _ _ |>.trans
      (max_le (Q_spec e k).2.le ((shape_degree _ _ _ _).trans hk))) hf)
  apply tendsto_nhds_unique (mom _ hd)
  apply supp _ hd
  filter_upwards [fit] with u hu hdiag r hr
  have eq := hu hdiag r hr
  rw [trace_eq _ e k he, hw', ← sub_eq_zero, ← mul_sub] at eq
  rw [eval_mul,eval_sub]
  rcases mul_eq_zero.mp eq with h|h
  · have he1 : e = 1 := by
      by_contra hn
      rw [show e=0 by omega, pow_zero] at h
      exact one_ne_zero h
    rw [he1,pow_one] at h
    rw [h, _root_.zero_pow (by decide : 2 ≠ 0), hf0 he1, mul_zero]
  · rw [h,zero_mul]

/-- Analytic data used for one putative lift. The value r is the rank
accounted for by the cusps in the parity row. Saturation need only give
some row of that parity, with no specified entries. -/
structure Evidence (x z : V → ℝ) (k e : ℕ) where
  L : ℕ → ℝ[X] →ₗ[ℝ] ℝ
  r : ℝ
  pos : Rank.Positive L (k+2)
  low : Rank.Moments atTop L 4
  supp : Respects x z L (k+2)
  lim : Tendsto (fun s => L s (Rank.test e k)) atTop (𝓝 r)
  cap : r ≤ ((2*k+e+1 : ℕ) : ℝ)
  saturated : r = ((2*k+e+1 : ℕ) : ℝ) → ∃ w, RightParity e w ∧
    ∀ᶠ u in cofinite, x u = z u → agrees w (2*k+e) (x u) (x u)

theorem necessary {k e : ℕ} (he : e ≤ 1) (hm : 5 ≤ 2*k+e) (a : Evidence x z k e) :
    2*k+e ∈ D x z := by
  have lim : Tendsto (Rank.pairing e {k} (fun _ => 1) a.L) atTop (𝓝 a.r) := by
    unfold Rank.pairing
    simpa [Rank.pairing] using a.lim
  obtain ⟨hr,hmom⟩ := Rank.force he (Finset.mem_singleton_self k)
    (by simp) (by simp : ∀ i ∈ ({k} : Finset ℕ), 0 < (fun _ => (1:ℝ)) i)
    a.pos a.low lim (by simpa [Rank.total] using a.cap)
  obtain ⟨w,hw,fit⟩ := a.saturated (by simpa [Rank.total] using hr)
  have heq := rigidity he (by omega) a.supp hmom w hw fit
  refine ⟨hm,?_⟩
  filter_upwards [fit] with u hu hd
  have pos (r : ℤ) (hr : 1 ≤ r) : hit (c (x u) r) (2*k+e) :=
    (hu hd r hr).trans (heq _)
  intro r
  rcases lt_trichotomy r 0 with h|rfl|h
  · simpa only [c_neg] using pos (-r) (by omega)
  · rw [c_zero]; exact hit_two _
  · exact pos r h

/-- Interface for a set of higher lifts. The first direction models the
rank pairing of a putative lift. The second models availability of direct
sums of the listed cusps of the right parity and total rank. -/
structure Inputs (x z : V → ℝ) (A : Set ℕ) : Prop where
  higher : A ⊆ full
  pairing : ∀ k e, e ≤ 1 → 2*k+e ∈ A → Nonempty (Evidence x z k e)
  sums : ∀ (m : ℕ) (w : Fusion.Vec), 5 ≤ m → w.Nonneg → RightParity (m%2) w →
    Fusion.eval w 2 2 = (m:ℝ)+1 → (∀ᶠ u in cofinite, agrees w m (x u) (z u)) → m ∈ A

variable {A B : Set ℕ}

theorem identify (ha : aligned x z) (h : Inputs x z A) : A = D x z := by
  ext m
  constructor
  · intro hm
    have hh : 5 ≤ m := h.higher hm
    have hrep : 2*(m/2) + m%2 = m := by omega
    obtain ⟨a⟩ := h.pairing (m/2) (m%2) (by omega) (by rwa [hrep])
    rw [← hrep]
    exact necessary (by omega) (by omega) a
  · intro hm
    rw [← degrees_eq _ _ ha] at hm
    exact h.sums m (Fusion.v m) hm.1 (Fusion.nonneg m) (Fusion.parity m)
      (Fusion.rank_eq m) hm.2

/-- Conditional form of the higher-lift trichotomy. -/
theorem classification (ha : aligned x z) (h : Inputs x z A) (h' : Inputs z x B) :
    A = B ∧ (A = ∅ ∨ A = E ∨ A = full) ∧
    (A = full ↔ Regular x z) ∧
    (A = E ↔ Restricted x z ∧ {u | x u = z u ∧ (x u)^2 = 2}.Infinite) ∧
    (A = ∅ ↔ {u | x u = z u ∧ ¬ordinary (x u) ∧ (x u)^2 ≠ 2}.Infinite) := by
  rw [identify ha h, identify (aligned_swap x z ha) h']
  exact ⟨exchange _ _, (trichotomy _ _).2, full_iff _ _, middle_iff _ _, empty_iff _ _⟩

theorem isolated_lift (ha : aligned x z) (h : Inputs x z A) (h' : Inputs z x B)
    {m : ℕ} (hm : m ∈ A) (hE : m ∉ E) : A = full ∧ B = full := by
  rw [identify ha h] at hm ⊢
  rw [identify (aligned_swap x z ha) h']
  exact forces_all x z hm hE

end Isolated.Bridge
