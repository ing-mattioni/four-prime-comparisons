import TraceComparison.Counts
import Mathlib.Algebra.BigOperators.Field

/-!
# Comparing the absolute values in a mixed pair

Write X for the squared dihedral magnitude and Y for the other squared
magnitude. On the split side the fibre estimate uses only nonnegativity
and the first moment of Y. We count the two ends of the cyclic range
explicitly. The input about the roots of unity is isolated in `FiniteInput`.
For infinite order we use a partition into two regions with known masses.

These are inequalities between real numbers. Passing from arithmetic
prime sets to this model, including the moment estimates and the
classification of the inert contributions, is external.
-/

noncomputable section
namespace TraceComparison.Magnitudes

open Finset

/-- Weight of the event that the dihedral magnitude is larger. -/
def below {ι : Type*} (s : Finset ι) (w X Y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, if Y i < X i then w i else 0

/-- Weighted Markov inequality in a form that also works for an arc.
The threshold t is any common lower bound for X on the region.
The weights need not be normalized. -/
theorem weighted_markov {ι : Type*} (s : Finset ι) (w X Y : ι → ℝ)
    {t mass : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hY : ∀ i ∈ s, 0 ≤ Y i)
    (ht : ∀ i ∈ s, t ≤ X i) (hm : ∑ i ∈ s, w i = mass)
    (hmoment : ∑ i ∈ s, w i * Y i ≤ mass) :
    0 ≤ below s w X Y ∧ t * (mass - below s w X Y) ≤ mass := by
  constructor
  · apply sum_nonneg
    intro i hi
    split
    · exact hw _ hi
    · exact le_rfl
  · apply le_trans _ hmoment
    rw [← hm, below, ← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro i hi
    split
    · simpa using mul_nonneg (hw i hi) (hY i hi)
    · next h =>
      rw [sub_zero, mul_comm t]
      exact mul_le_mul_of_nonneg_left ((ht i hi).trans (not_lt.mp h)) (hw i hi)

/-- Inside one fibre X is a constant x. The mass p of Y < x
is measured relative to that fibre. -/
structure FibreEstimate (x p : ℝ) : Prop where
  nonneg : 0 ≤ p
  moment : x * (1 - p) ≤ 1

theorem finite_fibre {ι : Type*} (s : Finset ι) (w Y : ι → ℝ) (x : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hY : ∀ i ∈ s, 0 ≤ Y i)
    (hm : ∑ i ∈ s, w i = 1) (hmoment : ∑ i ∈ s, w i * Y i ≤ 1) :
    FibreEstimate x (below s w (fun _ => x) Y) := by
  obtain ⟨a, b⟩ := weighted_markov s w (fun _ => x) Y (t := x)
    hw hY (fun _ _ => le_rfl) hm hmoment
  exact ⟨a, b⟩

theorem FibreEstimate.markov {x p : ℝ} (h : FibreEstimate x p) (hx : 0 < x) :
    1 - 1/x ≤ p := by
  have b : 1 - p ≤ 1/x := (le_div_iff₀ hx).mpr (by rw [mul_comm]; exact h.moment)
  linarith

theorem FibreEstimate.half {x p : ℝ} (h : FibreEstimate x p) (hx : 2 ≤ x) :
    1/2 ≤ p := by
  have hdiv : 1/x ≤ 1/2 := (div_le_iff₀ (by linarith : 0 < x)).mpr (by linarith)
  linarith [h.markov (by linarith)]

theorem FibreEstimate.strict {x p : ℝ} (h : FibreEstimate x p) (hx : 2 < x) :
    1/2 < p := by
  have hdiv : 1/x < 1/2 := (div_lt_iff₀ (by linarith : 0 < x)).mpr (by linarith)
  linarith [h.markov (by linarith)]

/-- Hypotheses on the indexed fibres j = 0,...,m-1.
For X(j) = 2 + 2 cos(2πj/m), the last three conditions use the identity,
the closed right semicircle, and one point in its interior. -/
structure FiniteInput (m : ℕ) (X P : ℕ → ℝ) : Prop where
  order : 2 ≤ m
  fibre : ∀ j < m, FibreEstimate (X j) (P j)
  identity : X 0 = 4
  arc : ∀ j < m, (4*j ≤ m ∨ 4*(m-j) ≤ m) → 2 ≤ X j
  interior : 4 < m → 2 < X 1

def average (m : ℕ) (P : ℕ → ℝ) : ℝ := (∑ j ∈ range m, P j) / m

/-- There are k = ⌊m/4⌋ nonidentity exponents at each end of the range.
The identity contributes at least 3/4. The exponent 1 makes the estimate
strict for m > 4. -/
theorem finite_sum {m : ℕ} {X P : ℕ → ℝ} (h : FiniteInput m X P) :
    ((m/4 : ℕ) : ℝ) + 3/4 ≤ ∑ j ∈ range m, P j ∧
    (4 < m → ((m/4 : ℕ) : ℝ) + 3/4 < ∑ j ∈ range m, P j) := by
  have hm := h.order
  let k := m / 4
  have hk : k = m / 4 := rfl
  have hzero : (3:ℝ)/4 ≤ P 0 := by
    have hz := h.fibre 0 (by omega)
    rw [h.identity] at hz
    linarith [hz.moment]
  have front (i : ℕ) (hi : i ∈ range k) : (1:ℝ)/2 ≤ P (i+1) := by
    have hi' := mem_range.mp hi
    exact (h.fibre _ (by omega)).half (h.arc _ (by omega) (.inl (by omega)))
  have back (i : ℕ) (hi : i ∈ range k) : (1:ℝ)/2 ≤ P (m-k+i) := by
    have hi' := mem_range.mp hi
    exact (h.fibre _ (by omega)).half (h.arc _ (by omega) (.inr (by omega)))
  have sub : range (k+1) ⊆ range (m-k) := by
    intro i hi
    exact mem_range.mpr (by have := mem_range.mp hi; omega)
  have lower : (∑ i ∈ range k, P (i+1)) + P 0 ≤ ∑ i ∈ range (m-k), P i := by
    rw [← sum_range_succ']
    apply sum_le_sum_of_subset_of_nonneg sub
    intro i hi _
    exact (h.fibre _ (by have := mem_range.mp hi; omega)).nonneg
  have decomposition : (∑ i ∈ range m, P i) =
      (∑ i ∈ range (m-k), P i) + ∑ i ∈ range k, P (m-k+i) := by
    simpa only [show m-k+k = m by omega] using sum_range_add P (m-k) k
  have hconst : (∑ _i ∈ range k, (1:ℝ)/2) = (k:ℝ)/2 := by
    rw [sum_const, card_range, nsmul_eq_mul]
    ring
  have hb := sum_le_sum back
  rw [hconst] at hb
  change (k:ℝ) + 3/4 ≤ _ ∧ (4 < m → (k:ℝ) + 3/4 < _)
  rw [decomposition]
  constructor
  · have hf := sum_le_sum front
    rw [hconst] at hf
    linarith
  · intro hm'
    have hstrict : (1:ℝ)/2 < P (0+1) :=
      (h.fibre 1 (by omega)).strict (h.interior hm')
    have hf := sum_lt_sum front ⟨0, mem_range.mpr (by omega), hstrict⟩
    rw [hconst] at hf
    linarith

theorem finite_split {m : ℕ} {X P : ℕ → ℝ} (h : FiniteInput m X P) :
    1/4 ≤ average m P ∧ (average m P = 1/4 → m = 3) := by
  have hm := h.order
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hfloor : (m:ℝ) ≤ 4 * ((m/4 : ℕ) : ℝ) + 3 := by
    exact_mod_cast (show m ≤ 4 * (m / 4) + 3 by omega)
  obtain ⟨lo, strict⟩ := finite_sum h
  unfold average
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith
  · intro he
    have e := (div_eq_iff hp.ne').mp he
    have hc : (m:ℝ) = 4 * ((m/4 : ℕ) : ℝ) + 3 := by linarith
    have hn : m = 4 * (m / 4) + 3 := by exact_mod_cast hc
    by_contra hn3
    linarith [strict (by omega)]

/-- For infinite order, partition the semicircle X ≥ 2 into X ≥ 3 and
its complement there. An inner mass r improves 1/4 by r/6. Both Markov
bounds have the unnormalized form given by `weighted_markov`. -/
theorem arc_split {r inner outer split : ℝ}
    (hi : 3 * (r - inner) ≤ r)
    (ho : 2 * (1/2 - r - outer) ≤ 1/2 - r)
    (hs : inner + outer ≤ split) :
    1/4 + r/6 ≤ split := by
  linarith

/-- X ≥ 3 on an arc of normalized length 1/3. -/
theorem infinite_split {inner outer split : ℝ}
    (hi : 3 * (1/3 - inner) ≤ 1/3)
    (ho : 2 * (1/2 - 1/3 - outer) ≤ 1/2 - 1/3)
    (hs : inner + outer ≤ split) :
    11/36 ≤ split := by
  linarith [arc_split hi ho hs]

inductive Kind where
  | generic | tetra | octa | sign
  deriving DecidableEq

/-- Absolute lower bounds for the inert contribution where Y is positive.
In the three finite-image cases the zeros are counted in `Counts.inert`. -/
def inertLower : Kind → ℝ
  | .generic => 1/3
  | .tetra => 1/2 - Counts.inert .even
  | .octa => 1/2 - Counts.inert .full
  | .sign => 1/2 - Counts.inert .odd

theorem inert_values :
    inertLower .generic = 1/3 ∧ inertLower .tetra = 3/8 ∧
    inertLower .octa = 5/16 ∧ inertLower .sign = 1/4 := by
  obtain ⟨he, hf, ho⟩ := Counts.inert_values
  norm_num [inertLower, he, hf, ho]

theorem inert_quarter (kind : Kind) :
    1/4 ≤ inertLower kind ∧ (inertLower kind = 1/4 → kind = .sign) := by
  obtain ⟨hg, ht, ho, hs⟩ := inert_values
  cases kind <;> norm_num [hg, ht, ho, hs]

/-- Variables d, p, u stand for the lower proportions with X > Y, X < Y,
X ≠ Y over the ground field. Only a one-sided inequality is needed to
combine the two disjoint lower bounds. -/
theorem three_bounds {kind : Kind} {split d p u : ℝ}
    (hs : 1/4 ≤ split) (hd : split/2 ≤ d) (hp : inertLower kind ≤ p)
    (hu : d + p ≤ u) :
    1/8 ≤ d ∧ 1/4 ≤ p ∧ 3/8 ≤ u ∧
      (u = 3/8 → kind = .sign ∧ split = 1/4 ∧ d = 1/8 ∧ p = 1/4) := by
  obtain ⟨hi, hi'⟩ := inert_quarter kind
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  intro he
  exact ⟨hi' (by linarith), by linarith, by linarith, by linarith⟩

theorem finite_bounds {m : ℕ} {X P : ℕ → ℝ} {kind : Kind} {d p u : ℝ}
    (h : FiniteInput m X P) (hd : average m P / 2 ≤ d)
    (hp : inertLower kind ≤ p) (hu : d + p ≤ u) :
    1/8 ≤ d ∧ 1/4 ≤ p ∧ 3/8 ≤ u ∧
      (u = 3/8 → kind = .sign ∧ m = 3 ∧ d = 1/8 ∧ p = 1/4) := by
  obtain ⟨hs, hc⟩ := finite_split h
  obtain ⟨a, b, c, e⟩ := three_bounds hs hd hp hu
  refine ⟨a, b, c, ?_⟩
  intro he
  obtain ⟨h₁, h₂, h₃⟩ := e he
  exact ⟨h₁, hc h₂, h₃⟩

theorem infinite_bounds {inner outer split d p u : ℝ} {kind : Kind}
    (hi : 3 * (1/3 - inner) ≤ 1/3)
    (ho : 2 * (1/2 - 1/3 - outer) ≤ 1/2 - 1/3)
    (hs : inner + outer ≤ split) (hd : split/2 ≤ d)
    (hp : inertLower kind ≤ p) (hu : d + p ≤ u) :
    11/72 ≤ d ∧ 1/4 ≤ p ∧ 29/72 ≤ u ∧ 3/8 < u := by
  have hc := infinite_split hi ho hs
  have ht := (inert_quarter kind).1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

open Projective

/-- Count a relation on the squared magnitudes (X,Y) in the joint
image for m = 3. Both magnitude labels are defined in this range. -/
def cubicCount (linked : Bool) (rel : ℕ → ℕ → Bool) : ℕ :=
  ((List.range 3).map fun j =>
    (rows (fibreAt (Counts.signModel linked) j)).countP fun g =>
      match magnitude (smallOrder 3 j), magnitude (order g) with
      | some x, some y => rel x y
      | _, _ => false).sum

def cubicSize (linked : Bool) : ℕ :=
  ((List.range 3).map fun j =>
    (rows (fibreAt (Counts.signModel linked) j)).length).sum

theorem cubic_counts :
    cubicSize false = 36 ∧ cubicCount false (· > ·) = 17 ∧
    cubicCount false (· < ·) = 2 ∧
    cubicSize true = 12 ∧ cubicCount true (· > ·) = 3 ∧
    cubicCount true (· < ·) = 0 := by decide +kernel

/-- Absolute proportions for m = 3 over the sign field. The dihedral
magnitude can be larger only on the split side. -/
def cubicD (linked : Bool) : ℝ :=
  (cubicCount linked (· > ·) : ℝ) / cubicSize linked / 2

def cubicPi (linked : Bool) : ℝ :=
  inertLower .sign + (cubicCount linked (· < ·) : ℝ) / cubicSize linked / 2

theorem cubic_values :
    cubicD false = 17/72 ∧ cubicPi false = 5/18 ∧
    cubicD true = 1/8 ∧ cubicPi true = 1/4 ∧
    cubicD true + cubicPi true = 3/8 := by
  obtain ⟨a, b, c, d, e, f⟩ := cubic_counts
  have hs := inert_values.2.2.2
  norm_num [cubicD, cubicPi, a, b, c, d, e, f, hs]

/-- Equality in the third bound. The only extra input beyond
`finite_bounds` identifies the proportions with the joint-image count
when m = 3 over the sign field. No determinant condition enters. -/
theorem finite_equality {m : ℕ} {X P : ℕ → ℝ} {kind : Kind} {d p u : ℝ}
    {linked : Bool} (h : FiniteInput m X P) (hd : average m P / 2 ≤ d)
    (hp : inertLower kind ≤ p) (hu : d + p ≤ u)
    (hc : kind = .sign → m = 3 →
      d = cubicD linked ∧ p = cubicPi linked ∧ u = d + p) :
    u = 3/8 ↔ kind = .sign ∧ m = 3 ∧ linked = true := by
  obtain ⟨hfalse, _, _, _, htrue⟩ := cubic_values
  constructor
  · intro he
    obtain ⟨hk, hm, h₁, _⟩ := (finite_bounds h hd hp hu).2.2.2 he
    refine ⟨hk, hm, ?_⟩
    have hc' := (hc hk hm).1
    cases linked with
    | true => rfl
    | false => linarith
  · rintro ⟨hk, hm, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := hc hk hm
    rw [h₃, h₁, h₂, htrue]

end TraceComparison.Magnitudes
