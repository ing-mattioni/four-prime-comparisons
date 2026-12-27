import TraceComparison.Counts

/-!
# Local isomorphism and rotation of traces over the sign field

These arguments start after the reduction to the sign field. For local
isomorphism we state the arithmetic inputs separately in `Local.Input`.
For a rotated comparison, the determinant test uses the order of the
square of the phase. As in `Sign`, zero represents an infinite order.
-/

namespace TraceComparison.Local

/-- Cases for the quotient of the two central characters. -/
inductive Quotient where
  | trivial
  | sign
  | nontrivialOnK
  deriving DecidableEq

/-- Arithmetic inputs for local isomorphism failure of density d.

* With equal central characters the determinant test is automatic, and
  trace equality suffices.
* For the sign quotient no inert place agrees.
* For nontrivial restriction to K, at most half the inert places pass
  the determinant test. Half of those are transpositions. The absolute
  inert contribution is thus bounded by `fibre / 4`, where `fibre` is the
  conditional proportion passing the test. If m divides three then
  the kernel of the cubed rotation character is the whole group, so n
  cannot be one.

The split side uses only the necessary condition of trace agreement. -/
inductive Input (d : ℝ) (m n : ℕ) (linked : Bool) : Quotient → Prop where
  | trivial (hn : n = 1) (trace : d = 3/4 - Counts.split m n linked / 2) :
      Input d m n linked .trivial
  | sign (miss : 1 - d ≤ Counts.split m n linked / 2) :
      Input d m n linked .sign
  | nontrivialOnK (fibre : ℝ) (half : fibre ≤ 1/2)
      (inert : 1 - d ≤ fibre / 4 + Counts.split m n linked / 2)
      (order : m ∣ 3 → n ≠ 1) :
      Input d m n linked .nontrivialOnK

theorem sign_exclusion {m n : ℕ} {linked : Bool} {d : ℝ}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) (h : Input d m n linked .sign) :
    13/16 ≤ d := by
  cases h with
  | sign miss =>
    have hb := Sign.density_bound (n := n) hm hl
    rw [← Counts.sign_eq hm hl] at hb
    linarith

theorem nontrivial_exclusion {m n : ℕ} {linked : Bool} {d : ℝ}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) (h : Input d m n linked .nontrivialOnK) :
    23/32 ≤ d := by
  cases h with
  | nontrivialOnK fibre half inert order =>
    have hne : ¬ (linked = true ∧ m = 3 ∧ n = 1) := by
      rintro ⟨_, rfl, hn⟩
      exact order (by decide) hn
    have hc : 16 * (Sign.num m n linked : ℝ) ≤ 5 * Sign.den m n := by
      exact_mod_cast (Sign.secondSharp hm hl hne).1
    have hp : 0 < (Sign.den m n : ℝ) := by exact_mod_cast Sign.den_pos hm n
    have hb : Counts.split m n linked ≤ 5/16 := by
      rw [Counts.split_eq hm hl]
      apply (div_le_iff₀ hp).mpr
      linarith
    linarith

/-- Below the cutoff the central characters coincide, and local failure
has the trace-disagreement density at determinant order one. -/
theorem central_agreement {m n : ℕ} {linked : Bool} {d : ℝ} {δ : Quotient}
    (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m) (h : Input d m n linked δ)
    (hd : d ≤ 7/10) :
    δ = .trivial ∧ n = 1 ∧ d = Sign.density m 1 linked := by
  cases δ with
  | trivial =>
    cases h with
    | trivial hn trace =>
      subst n
      exact ⟨rfl, rfl, trace.trans (Counts.sign_eq hm hl)⟩
  | sign => linarith [sign_exclusion hm hl h]
  | nontrivialOnK => linarith [nontrivial_exclusion hm hl h]

def spectrum (d : ℝ) : Prop :=
  d = 9/16 ∨ d = 19/32 ∨ d = 91/144 ∨ d = 193/288 ∨ d = 43/64 ∨ d = 65/96

/-- Exact image of the sign-field formulas at determinant order one. -/
theorem spectrum_iff (d : ℝ) :
    spectrum d ↔ d ≤ 7/10 ∧ ∃ (m : ℕ) (linked : Bool),
      2 ≤ m ∧ (linked = true → 3 ∣ m) ∧ d = Sign.density m 1 linked := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨by norm_num, 3, true, by decide, by decide, ?_⟩
      norm_num [Sign.density, Sign.num, Sign.den, Sign.A, Sign.B, Sign.mult, Sign.fin]
    · refine ⟨by norm_num, 6, true, by decide, by decide, ?_⟩
      norm_num [Sign.density, Sign.num, Sign.den, Sign.A, Sign.B, Sign.mult, Sign.fin]
    · refine ⟨by norm_num, 3, false, by decide, by decide, ?_⟩
      norm_num [Sign.density, Sign.num, Sign.den, Sign.A, Sign.B, Sign.mult, Sign.fin]
    · refine ⟨by norm_num, 6, false, by decide, by decide, ?_⟩
      norm_num [Sign.density, Sign.num, Sign.den, Sign.A, Sign.B, Sign.mult, Sign.fin]
    · refine ⟨by norm_num, 12, true, by decide, by decide, ?_⟩
      norm_num [Sign.density, Sign.num, Sign.den, Sign.A, Sign.B, Sign.mult, Sign.fin]
    · refine ⟨by norm_num, 2, false, by decide, by decide, ?_⟩
      norm_num [Sign.density, Sign.num, Sign.den, Sign.A, Sign.B, Sign.mult, Sign.fin]
  · rintro ⟨hd, m, linked, hm, hl, rfl⟩
    have hr := (Sign.density_le_iff hm hl).mp hd
    simp [Sign.rows] at hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [spectrum, Sign.density, Sign.num, Sign.den, Sign.A, Sign.B, Sign.mult, Sign.fin]

/-- Joint classification of the quotient and the numerical density.
Existence here means existence of parameters satisfying the input model. -/
theorem classification (d : ℝ) (δ : Quotient) :
    (d ≤ 7/10 ∧ ∃ (m n : ℕ) (linked : Bool),
      2 ≤ m ∧ (linked = true → 3 ∣ m) ∧ Input d m n linked δ) ↔
      δ = .trivial ∧ spectrum d := by
  constructor
  · rintro ⟨hd, m, n, linked, hm, hl, h⟩
    obtain ⟨hδ, _, he⟩ := central_agreement hm hl h hd
    exact ⟨hδ, (spectrum_iff d).mpr ⟨hd, m, linked, hm, hl, he⟩⟩
  · rintro ⟨rfl, hs⟩
    obtain ⟨hd, m, linked, hm, hl, he⟩ := (spectrum_iff d).mp hs
    exact ⟨hd, m, 1, linked, hm, hl, .trivial rfl (he.trans (Counts.sign_eq hm hl).symm)⟩

end TraceComparison.Local

namespace TraceComparison.Rotated

/-- Sign-field density at an arbitrary frequency of determinant matches. -/
noncomputable def density (m : ℕ) (linked : Bool) (u : ℝ) : ℝ :=
  3/4 - ((Sign.A m linked : ℝ) + Sign.B m linked * u) / (24 * m) / 2

/-- The order ℓ of the squared phase divides a positive n precisely when that
phase square belongs to the cyclic group of order n. At n = 0 the
frequency is zero even if divisibility holds. -/
noncomputable def frequency (ℓ n : ℕ) : ℝ := if ℓ ∣ n then 1 / (n : ℝ) else 0

/-- The unit-square phase recovers the original trace comparison. -/
theorem unit {m n : ℕ} {linked : Bool} (hm : 2 ≤ m) :
    density m linked (frequency 1 n) = Sign.density m n linked := by
  have hp : 0 < m := by omega
  cases n with
  | zero =>
    simp [density, frequency, Sign.density, Sign.num, Sign.den, Sign.mult, Sign.fin]
  | succ k =>
    simp [density, frequency, Sign.density, Sign.num, Sign.den, Sign.mult, Sign.fin]
    field_simp

/-- The rational endpoint inequalities interpolate over all real weights. -/
theorem envelope {m : ℕ} {linked : Bool} (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m)
    {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1/2) :
    11/16 - 3 * u / 32 ≤ density m linked u := by
  have hp : 0 < m := by omega
  have h₀ : (Sign.A m linked : ℝ) ≤ 3 * m := by
    exact_mod_cast (Sign.endpoints hm hl).1
  have h₁ : 4 * (Sign.A m linked : ℝ) + 2 * Sign.B m linked ≤ 21 * m := by
    exact_mod_cast (Sign.endpoints hm hl).2.1
  have h₀' := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ 1 - 2 * u by linarith)
  have h₁' := mul_le_mul_of_nonneg_right h₁ hu
  have hq : ((Sign.A m linked : ℝ) + Sign.B m linked * u) / (24 * m) ≤
      1/8 + 3 * u / 16 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  unfold density
  linarith

theorem frequency_bounds (ℓ n : ℕ) :
    0 ≤ frequency ℓ n ∧ frequency ℓ n ≤ 1 / (ℓ : ℝ) := by
  unfold frequency
  by_cases hn : n = 0
  · subst n
    simp
  split
  next hd =>
    have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (fun e => hn (by simpa [e] using hd))
    have h : (ℓ : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    exact ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) (by positivity) h⟩
  next => exact ⟨le_rfl, by positivity⟩

noncomputable def lower (ℓ : ℕ) : ℝ := if ℓ = 1 then 9/16 else Sign.family ℓ

/-- The lower bound as a function of the order of the phase square,
including order zero (infinity). -/
theorem bound {m : ℕ} {linked : Bool} (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m)
    (ℓ n : ℕ) : lower ℓ ≤ density m linked (frequency ℓ n) := by
  by_cases h : ℓ = 1
  · subst ℓ
    rw [unit hm]
    exact Sign.density_bound hm hl
  obtain ⟨hu, hv⟩ := frequency_bounds ℓ n
  have hs : 1 / (ℓ : ℝ) ≤ 1/2 := by
    by_cases hz : ℓ = 0
    · norm_num [hz]
    · have hℓ : (2 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 2 ≤ ℓ)
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hℓ
  apply le_trans _ (envelope hm hl hu (hv.trans hs))
  rw [lower, if_neg h, Sign.family]
  rw [show (3 : ℝ) / (32 * ℓ) = 3 * (1 / (ℓ : ℝ)) / 32 by
    rw [div_mul_eq_div_div]
    ring]
  linarith

/-- Explicit model witnesses for all phase orders. -/
theorem sharp (ℓ : ℕ) :
    ∃ (m n : ℕ), 2 ≤ m ∧ 3 ∣ m ∧ density m true (frequency ℓ n) = lower ℓ := by
  by_cases h : ℓ = 1
  · subst ℓ
    refine ⟨3, 1, by decide, by decide, ?_⟩
    norm_num [density, frequency, lower, Sign.A, Sign.B]
  · refine ⟨6, ℓ, by decide, by decide, ?_⟩
    rw [lower, if_neg h, Sign.family, frequency, if_pos (dvd_refl _)]
    norm_num [density, Sign.A, Sign.B]
    rw [div_mul_eq_div_div]
    ring

/-- At infinite phase order the range through the cutoff is a singleton. -/
theorem infinite_order {m : ℕ} {linked : Bool} (hm : 2 ≤ m) (hl : linked = true → 3 ∣ m)
    (n : ℕ) :
    density m linked (frequency 0 n) ≤ 7/10 ↔ density m linked (frequency 0 n) = 11/16 := by
  have h : frequency 0 n = frequency 1 0 := by
    cases n <;> simp [frequency]
  rw [h, unit hm, Sign.density_le_iff hm hl]
  constructor
  · intro hr
    simp [Sign.rows] at hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [Sign.density, Sign.num, Sign.den, Sign.A, Sign.B, Sign.mult, Sign.fin]
  · intro he
    exact (Sign.density_le_iff hm hl).mp (by rw [he]; norm_num)

end TraceComparison.Rotated
