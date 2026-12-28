import Isolated.Factors
import Isolated.Double

/-!
# Transport of the double-angle equation

For any embedding into the complex numbers we classify the interpolation
coefficients. In even degree normalize the constant term to 1. In odd
degree normalize the value at 1 to 0 or 1. Neither change alters the
double-angle equation, which uses only squares.
-/
noncomputable section
namespace Isolated.Obstructions

private theorem signs0 (m : ℕ) (h : m%2 = 0) : p 0 m = 1 ∨ p 0 m = -1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp [p]
  | one => omega
  | more m ih _ =>
    rw [p, zero_mul, zero_sub]
    rcases ih (by omega) with hh|hh <;> simp [hh]

private theorem signs1 (m : ℕ) : p 1 m = 1 ∨ p 1 m = -1 ∨ p 1 m = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 3
    · interval_cases m <;> norm_num [p]
    obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3, by omega⟩
    have hu : p 1 (k+3) = -p 1 k := by rw [p,p]; ring
    rw [hu]
    rcases ih k (by omega) with hh|hh|hh <;> simp [hh]

variable (φ : ℝ →+* ℂ)

private theorem norm_le_one {a : ℂ} (ha : a = 1 ∨ a = -1 ∨ a = 0) : ‖a‖ ≤ 1 := by
  rcases ha with rfl|rfl|rfl <;> simp

private theorem bound_ev {a b : ℂ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1 ∨ b = 0) (m : ℕ) (hm : 258 ≤ m) :
    21 ≤ ‖a*(((m:ℂ)+1)/12+a/4-b/3)‖ := by
  let L : ℂ := ((m:ℂ)+1)/12+a/4-b/3
  have ha' : ‖a‖ = 1 := by rcases ha with rfl|rfl <;> simp
  rw [norm_mul,ha',one_mul]
  have hi : ‖((m:ℂ)+1)‖ ≤ ‖12*L‖ + ‖3*a‖ + ‖4*b‖ := by
    calc
      _ = ‖12*L-3*a+4*b‖ := by congr 1; unfold L; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
  rw [← Nat.cast_add_one, Complex.norm_natCast, norm_mul, norm_mul, norm_mul, ha'] at hi
  norm_num at hi
  change 21 ≤ ‖L‖
  have hm' : (258:ℝ) ≤ m := by exact_mod_cast hm
  linarith [norm_le_one hb]

private theorem bound_od {a b : ℂ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1 ∨ b = 0) (m : ℕ) (hm : 67 ≤ m) :
    11 ≤ ‖a*(((m:ℂ)+1)/6-b/3)‖ := by
  let L : ℂ := ((m:ℂ)+1)/6-b/3
  have ha' : ‖a‖ = 1 := by rcases ha with rfl|rfl <;> simp
  rw [norm_mul,ha',one_mul]
  have hi : ‖((m:ℂ)+1)‖ ≤ ‖6*L‖ + ‖2*b‖ := by
    calc
      _ = ‖6*L+2*b‖ := by congr 1; unfold L; ring
      _ ≤ _ := norm_add_le _ _
  rw [← Nat.cast_add_one, Complex.norm_natCast, norm_mul, norm_mul] at hi
  norm_num at hi
  change 11 ≤ ‖L‖
  have hm' : (67:ℝ) ≤ m := by exact_mod_cast hm
  linarith [norm_le_one hb]

private theorem lift_one (m : ℕ) :
    φ (p 1 m) = 1 ∨ φ (p 1 m) = -1 ∨ φ (p 1 m) = 0 := by
  rcases signs1 m with h|h|h <;> simp [h]

private theorem lift_zero (m : ℕ) (he : m%2=0) :
    φ (p 0 m) = 1 ∨ φ (p 0 m) = -1 := by
  rcases signs0 m he with h|h <;> simp [h]

private theorem evenI_eq {m : ℕ} (he : m%2 = 0) (t : ℝ) :
    let a := φ (p 0 m)
    let b := φ (p 1 m)
    evenI (a*(((m:ℂ)+1)/12+a/4-b/3)) (a*b) (φ t) = a * φ (interp m t) := by
  dsimp only
  unfold evenI
  simp only [interp, he, if_true, map_add, map_sub, map_mul, map_one,
    map_ofNat, map_div₀, map_natCast]
  rcases lift_zero φ m he with h|h <;> rw [h] <;> ring

private theorem oddI_eq {m : ℕ} (he : m%2 = 1) (a : ℂ) (t : ℝ) :
    let b := φ (p 1 m)
    oddI (a*(((m:ℂ)+1)/6-b/3)) (a*b) (φ t) = a * φ (interp m t) := by
  dsimp only
  unfold oddI
  simp only [interp, he, one_ne_zero, if_false, map_add, map_sub, map_mul, map_one,
    map_ofNat, map_div₀, map_natCast]
  ring

/-- The signed leading coefficient is at least 21 in modulus. -/
theorem normalize_even (m : ℕ) (hm : 258 ≤ m) (he : m%2 = 0)
    {t : ℝ} (ht : auxTwo m t = 0) :
    ∃ A B : ℂ, 21 ≤ ‖A‖ ∧ (B = 1 ∨ B = -1 ∨ B = 0) ∧ ev A B (φ t) = 0 := by
  let b := φ (p 1 m)
  have hb := lift_one φ m
  let a := φ (p 0 m)
  have ha := lift_zero φ m he
  refine ⟨a*(((m:ℂ)+1)/12+a/4-b/3),a*b,bound_ev ha hb m hm,?_,?_⟩
  · unfold a b
    rcases ha with h|h <;> rcases hb with i|i|i <;> simp [h,i]
  have h := congrArg φ ht
  simp only [auxTwo, he, mul_zero, pow_zero, mul_one, map_zero, map_mul, map_add,
    map_sub, map_pow, map_ofNat] at h
  unfold ev g a b
  have hg : (φ t - 2)^2 = φ ((t - 2)^2) := by simp only [map_pow,map_sub,map_ofNat]
  rw [hg, evenI_eq φ he, evenI_eq φ he]
  rcases ha with e|e <;> rw [e] <;>
    linear_combination h

/-- The signed leading coefficient is at least 11 in modulus. -/
theorem normalize_odd (m : ℕ) (hm : 67 ≤ m) (he : m%2 = 1)
    {t : ℝ} (ht : auxTwo m t = 0) :
    ∃ A B : ℂ, 11 ≤ ‖A‖ ∧ (B = 1 ∨ B = 0) ∧ od A B (φ t) = 0 := by
  let b := φ (p 1 m)
  have hb := lift_one φ m
  obtain ⟨a,ha,hab⟩ : ∃ a : ℂ, (a = 1 ∨ a = -1) ∧ (a*b = 1 ∨ a*b = 0) := by
    unfold b
    rcases hb with h|h|h
    · exact ⟨1,by simp [h]⟩
    · exact ⟨-1,by simp [h]⟩
    · exact ⟨1,by simp [h]⟩
  refine ⟨a*(((m:ℂ)+1)/6-b/3),a*b,bound_od ha hb m hm,hab,?_⟩
  have h := congrArg φ ht
  simp only [auxTwo, he, mul_one, pow_one, map_zero, map_mul, map_add,
    map_sub, map_pow, map_ofNat] at h
  unfold od g b
  have hg : (φ t - 2)^2 = φ ((t - 2)^2) := by simp only [map_pow,map_sub,map_ofNat]
  rw [hg, oddI_eq φ he, oddI_eq φ he]
  rcases ha with e|e <;> rw [e] <;> simp only [map_pow,map_sub,map_ofNat] <;>
    linear_combination h

end Isolated.Obstructions
