import TraceComparison.Projective
import TraceComparison.Spectrum

/-!
# From projective counts to real comparison bounds

The counts are weighted in units of 1/48. Averaging over the cyclic
parameter divides their sum by a further m. Away from the sign field we
allow all determinants. Over the sign field, only the nonzero matches
are multiplied by the determinant frequency.
-/

namespace TraceComparison.Counts

open Projective

/-- Upper bound on conditional split agreement, omitting the determinant test. -/
noncomputable def upper (p : Model) (m : ℕ) : ℝ :=
  ((zero48 p m : ℝ) + nonzero48 p m) / (48 * m)

/-- Independent and linked cubic data select different projective fibres. -/
def signModel (linked : Bool) : Model := if linked then .cubic else .tetra

/-- Conditional split agreement with the determinant test at unit phase. -/
noncomputable def split (m n : ℕ) (linked : Bool) : ℝ :=
  ((zero48 (signModel linked) m : ℝ) +
    nonzero48 (signModel linked) m * (Sign.fin n : ℝ) / Sign.mult n) / (48 * m)

/-- Maximal conditional agreement for independent tetrahedral data. -/
theorem tetra_upper {m : ℕ} (hm : 2 ≤ m) : upper .tetra m ≤ 17/72 := by
  have hp : 0 < m := by omega
  have hb : 3 * (zero48 .tetra m + nonzero48 .tetra m) ≤ 34 * m := by
    obtain ⟨h₀, h₁⟩ := tetra_totals m hp
    rw [h₀, h₁]
    split <;> split <;> omega
  have hr : 3 * ((zero48 .tetra m : ℝ) + nonzero48 .tetra m) ≤ 34 * m := by
    exact_mod_cast hb
  unfold upper
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

/-- Maximal conditional agreement for independent octahedral data. -/
theorem octa_upper {m : ℕ} (hm : 2 ≤ m) : upper .octa m ≤ 19/96 := by
  have hp : 0 < m := by omega
  have hb : 2 * (zero48 .octa m + nonzero48 .octa m) ≤ 19 * m := by
    obtain ⟨h₀, h₁⟩ := octa_totals m hp
    rw [h₀, h₁]
    split <;> split <;> split <;> omega
  have hr : 2 * ((zero48 .octa m : ℝ) + nonzero48 .octa m) ≤ 19 * m := by
    exact_mod_cast hb
  unfold upper
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

/-- The order two exception is treated separately by changing presentation. -/
theorem quadratic_upper {m : ℕ} (hm : 4 ≤ m) (he : m % 2 = 0) :
    upper .quadratic m ≤ 29/144 := by
  have hp : 0 < m := by omega
  have hb : 3 * (zero48 .quadratic m + nonzero48 .quadratic m) ≤ 29 * m := by
    obtain ⟨h₀, h₁⟩ := quadratic_totals m hp he
    rw [h₀, h₁]
    split <;> split <;> split <;> omega
  have hr : 3 * ((zero48 .quadratic m : ℝ) + nonzero48 .quadratic m) ≤ 29 * m := by
    exact_mod_cast hb
  unfold upper
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem tetra_bound {m : ℕ} (hm : 2 ≤ m) :
    7/10 < 1 - 1/8 - upper .tetra m / 2 := by
  linarith [tetra_upper hm]

theorem octa_bound {m : ℕ} (hm : 2 ≤ m) :
    7/10 < 1 - 3/16 - upper .octa m / 2 := by
  linarith [octa_upper hm]

theorem quadratic_bound {m : ℕ} (hm : 4 ≤ m) (he : m % 2 = 0) :
    7/10 < 1 - 3/16 - upper .quadratic m / 2 := by
  linarith [quadratic_upper hm he]

/-- The two sums of projective weights give precisely the sign-field
coefficients, with a factor of two from the differing normalizations. -/
theorem sign_coefficients {m : ℕ} {linked : Bool} (hm : 2 ≤ m)
    (hl : linked = true → 3 ∣ m) :
    zero48 (signModel linked) m = 2 * Sign.A m linked ∧
    nonzero48 (signModel linked) m = 2 * Sign.B m linked := by
  have hp : 0 < m := by omega
  cases linked with
  | false =>
    obtain ⟨h₀, h₁⟩ := tetra_totals m hp
    simp [signModel, h₀, h₁, Sign.A, Sign.B, Nat.dvd_iff_mod_eq_zero]
    split <;> rfl
  | true =>
    obtain ⟨h₀, h₁⟩ := cubic_totals m hp (Nat.mod_eq_zero_of_dvd (hl rfl))
    simp [signModel, h₀, h₁, Sign.A, Sign.B, Nat.dvd_iff_mod_eq_zero]
    split <;> rfl

theorem split_eq {m n : ℕ} {linked : Bool} (hm : 2 ≤ m)
    (hl : linked = true → 3 ∣ m) :
    split m n linked = (Sign.num m n linked : ℝ) / Sign.den m n := by
  obtain ⟨h₀, h₁⟩ := sign_coefficients hm hl
  have hp : 0 < m := by omega
  have hn := Sign.mult_pos n
  unfold split Sign.num Sign.den
  rw [h₀, h₁]
  push_cast
  field_simp
  ring

theorem sign_eq {m n : ℕ} {linked : Bool} (hm : 2 ≤ m)
    (hl : linked = true → 3 ∣ m) :
    3/4 - split m n linked / 2 = Sign.density m n linked := by
  rw [split_eq hm hl]
  rfl

/-- Absolute agreement coming from simultaneous zeros on the inert side. -/
noncomputable def inert (f : Fibre) : ℝ :=
  (matchCount f 2 : ℝ) / (rows f).length / 2

theorem inert_values :
    inert .even = 1/8 ∧ inert .full = 3/16 ∧ inert .odd = 1/4 := by
  obtain ⟨he, hf, ho⟩ := inert_sixteenths
  obtain ⟨hs, ha, hd, _⟩ := fibre_sizes
  rw [ha] at he
  rw [hs] at hf
  rw [hd] at ho
  have he' : matchCount .even 2 = 3 := by omega
  have hf' : matchCount .full 2 = 9 := by omega
  have ho' : matchCount .odd 2 = 6 := by omega
  norm_num [inert, rows, he', hf', ho', hs, ha, hd]

end TraceComparison.Counts
