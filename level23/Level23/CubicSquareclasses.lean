module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Distinct squareclasses of the cubic discriminants 4 − 27m²

For n < m < 3n/2 the product of the discriminants is strictly between
the squares of two consecutive integers. An interval of this shape contains
arbitrarily many odd parameters. No squarefreeness assumption is needed.
-/

@[expose] public section

namespace Level23.CubicSquareclasses

private theorem between_squares (a p : ℤ) (ha : 1 ≤ a)
    (hl : (a - 1)^2 < p) (hu : p < a^2) : ¬ IsSquare p := by
  rintro ⟨z,hz⟩
  have he : |z|^2 = p := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h, pow_two, ← hz]
    · rw [abs_of_nonpos h, neg_sq, pow_two, ← hz]
  by_cases h : a ≤ |z|
  · have := pow_le_pow_left₀ (by omega : 0 ≤ a) h 2
    omega
  · have := pow_le_pow_left₀ (abs_nonneg z) (show |z| ≤ a - 1 by omega) 2
    omega

theorem distinct {m n : ℕ} (hmn : n < m) (hm : 2*m < 3*n) :
    ¬ IsSquare ((4 - 27 * (m : ℚ)^2) * (4 - 27 * (n : ℚ)^2)) := by
  suffices hh : ¬ IsSquare ((4 - 27 * (m : ℤ)^2) * (4 - 27 * (n : ℤ)^2)) by
    rw [← Rat.isSquare_intCast_iff] at hh
    push_cast at hh
    exact hh
  have h1 : (1 : ℤ) ≤ n := by omega
  have h2 : (2 : ℤ) * ((m : ℤ) - n) < n := by omega
  have h3 : (0 : ℤ) < m - n := by omega
  have h4 := mul_le_mul_of_nonneg_right (show (n : ℤ) ≤ m by omega)
    (show (0 : ℤ) ≤ n by omega)
  have h5 := pow_le_pow_left₀ (show (0 : ℤ) ≤ 2 * ((m : ℤ) - n) by omega) h2.le 2
  have h6 := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 1) h1 2
  have he : (4 - 27 * (m : ℤ)^2) * (4 - 27 * (n : ℤ)^2) =
      (27 * (m : ℤ) * n - 4)^2 - 108 * ((m : ℤ) - n)^2 := by ring
  rw [he]
  apply between_squares (27 * (m : ℤ) * n - 4)
  · linarith only [h4,h6]
  · linarith only [h4,h5,h6]
  · linarith only [sq_pos_of_pos h3]

/-- Every finite size occurs among pairwise inequivalent discriminants with odd parameters. -/
theorem family (N : ℕ) : ∃ f : Fin N → ℕ, (∀ i, Odd (f i)) ∧ ∀ i j, i ≠ j →
    ¬ IsSquare ((4 - 27 * (f i : ℚ)^2) * (4 - 27 * (f j : ℚ)^2)) := by
  refine ⟨fun i ↦ 2 * (2*N + i.val) + 1, fun i ↦ ⟨_,rfl⟩, ?_⟩
  intro i j hij
  dsimp only
  rcases Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun h ↦ hij (Fin.ext h)) with h|h
  · rw [mul_comm]
    exact distinct (by omega) (by omega)
  · exact distinct (by omega) (by omega)

/-- If two negative rational numbers acquire square roots in the same quadratic
number field, then their product is a square in ℚ. -/
theorem isSquare_mul_of_quadratic {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) {a b : ℚ} (ha : a < 0) (hb : b < 0) (x y : K)
    (hx : x^2 = algebraMap ℚ K a) (hy : y^2 = algebraMap ℚ K b) : IsSquare (a*b) := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hd⟩
  have hcard : Nat.card Gal(K/ℚ) = 2 := (IsGalois.card_aut_eq_finrank ℚ K).trans hd
  have huniq := (Nat.card_eq_two_iff' (1 : Gal(K/ℚ))).mp hcard
  have hs : x * y ∈ Set.range (algebraMap ℚ K) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) _).mpr
    intro σ
    by_cases hσ : σ = 1
    · rw [hσ]; rfl
    have hneg (z : K) (d : ℚ) (hd' : d < 0) (hz : z^2 = algebraMap ℚ K d) :
        σ z = -z := by
      have hh : (σ z)^2 = z^2 := by rw [← map_pow, hz, σ.commutes]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he|he
      · have ht : z ∈ Set.range (algebraMap ℚ K) := by
          apply (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) _).mpr
          intro τ
          by_cases hτ : τ = 1
          · rw [hτ]; rfl
          rw [huniq.unique hτ hσ, he]
        obtain ⟨r,rfl⟩ := ht
        rw [← map_pow] at hz
        exact (not_le_of_gt hd' ((algebraMap ℚ K).injective hz ▸ sq_nonneg r)).elim
      · exact he
    rw [map_mul, hneg x a ha hx, hneg y b hb hy, neg_mul_neg]
  obtain ⟨r,hr⟩ := hs
  refine ⟨r,(algebraMap ℚ K).injective ?_⟩
  rw [map_mul, map_mul, hr, ← sq, mul_pow, hx, hy]

end Level23.CubicSquareclasses
