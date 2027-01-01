module
public import Level23.FamLocalOrder
public import Level23.FamArithmetic
public import Mathlib.Data.Nat.Factorization.Induction

/-!
Sharp uniform bound on the normalized coefficients for the odd cubic family.
Only the two indices 3 and 15 can violate the bound |a(n)| ≤ √n.
-/
@[expose] public section
namespace Level23.Artin.CubicFamily
noncomputable section

variable (m : Parameter) (D : ℤ)

private theorem local_square (r k : ℕ) :
    localTerm r k ^ 2 ≤ ((k:ℤ)+1)^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_localTerm_le r k) 2

private theorem large_exponent (p k : ℕ) (hp : 3 ≤ p) (hk : 2 ≤ k) :
    4 * ((k:ℤ)+1)^2 ≤ 4 * (p:ℤ)^k ∧
    (5 ≤ p → 4 * ((k:ℤ)+1)^2 ≤ 3 * (p:ℤ)^k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num
    have h : (3:ℤ) ≤ p := by exact_mod_cast hp
    constructor
    · nlinarith
    · intro h'
      have h'' : (5:ℤ) ≤ p := by exact_mod_cast h'
      nlinarith
  | succ k hk ih =>
    have h₁ : (3:ℤ) ≤ p := by exact_mod_cast hp
    have h₂ : (2:ℤ) ≤ k := by exact_mod_cast hk
    have h₃ : (0:ℤ) ≤ (p:ℤ)^k := by positivity
    push_cast
    rw [pow_succ (p:ℤ)]
    constructor
    · nlinarith [ih.1]
    · intro h
      nlinarith [ih.2 h]

private theorem small_prime_two (k : ℕ) (hk : 0 < k) :
    4 * fourier m D (2^k)^2 ≤ 3 * ((2:ℤ)^k) := by
  have hp : (2:ℤ) ≤ 2^k := le_self_pow₀ (by decide) hk.ne'
  have h : code m D 2 ≠ 3 := by
    rw [code,dite_eq_left Nat.prime_two,ite_eq_right (two_family m).1,(two_family m).2]
    split <;> decide
  rw [fourier_power m D Nat.prime_two, localTerm, ite_eq_right h]
  split_ifs <;> norm_num <;> omega

private theorem away_three (n : ℕ) (hn : 1 < n) (h : ¬3 ∣ n) :
    5 * fourier m D n ^ 2 ≤ 4 * (n:ℤ) ∧
    (n ≠ 5 → 4 * fourier m D n ^ 2 ≤ 3 * (n:ℤ)) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero | one => omega
  | prime_pow p k hp hk =>
    suffices h' : (p^k:ℕ) = 5 ∧ fourier m D (p^k) ^ 2 ≤ 4 ∨
        4 * fourier m D (p^k) ^ 2 ≤ 3 * ((p^k:ℕ):ℤ) by
      rcases h' with ⟨he,h'⟩ | h'
      · rw [he] at h' ⊢
        norm_num
        omega
      exact ⟨by linarith [sq_nonneg (fourier m D (p^k))], fun _ => h'⟩
    by_cases h2 : p = 2
    · subst p
      right
      exact_mod_cast small_prime_two m D k hk
    have h3 : p ≠ 3 := fun e => h (e ▸ dvd_pow_self p hk.ne')
    have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    rw [fourier_power m D hp]
    have hs := local_square (code m D p) k
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk
    · simp only [pow_one]
      norm_num at hs
      rcases eq_or_lt_of_le hp5 with rfl | h5
      · exact Or.inl ⟨rfl,hs⟩
      right
      change 4 * localTerm (code m D p) 1 ^ 2 ≤ 3 * (p:ℤ)
      omega
    · right
      rw [Nat.cast_pow]
      exact le_trans (mul_le_mul_of_nonneg_left hs (by decide))
        ((large_exponent p k (by omega) hk).2 hp5)
  | coprime a b ha hb hc ia ib =>
    have H := (ia ha (fun e => h (dvd_mul_of_dvd_left e _))).1
    have G := (ib hb (fun e => h (dvd_mul_of_dvd_right e _))).1
    have J := mul_le_mul H G (by positivity) (by positivity)
    rw [fourier_mul m D hc, mul_pow, Nat.cast_mul]
    constructor
    · nlinarith [mul_nonneg (sq_nonneg (fourier m D a)) (sq_nonneg (fourier m D b))]
    · intro _
      nlinarith [mul_nonneg (sq_nonneg (fourier m D a)) (sq_nonneg (fourier m D b))]

private theorem prime_three (k : ℕ) (hk : k ≠ 1) : fourier m D (3^k)^2 ≤ (3:ℤ)^k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk'
  · simp [fourier_one]
  rw [fourier_power m D Nat.prime_three]
  have hh := (large_exponent 3 k (by decide) (by omega)).1
  norm_num at hh
  exact le_trans (local_square _ _) (by linarith)

theorem square_bound (n : ℕ) (h₃ : n ≠ 3) (h₁₅ : n ≠ 15) :
    fourier m D n ^ 2 ≤ (n:ℤ) := by
  by_cases hn : n = 0
  · simp [hn,fourier_zero]
  have h := Nat.ordProj_mul_ordCompl_eq_self n 3
  have ht := Nat.not_dvd_ordCompl Nat.prime_three hn
  have hc := Nat.coprime_ordCompl Nat.prime_three hn
  have hb := Nat.ordCompl_pos 3 hn
  generalize ordCompl[3] n = b at *
  generalize n.factorization 3 = k at *
  rw [← h, fourier_mul m D (hc.pow_left _),mul_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  by_cases hk : k = 1
  · subst k
    rw [pow_one] at h ⊢
    have he := (away_three m D b (by omega) ht).2 (by omega)
    rw [fourier_prime m D Nat.prime_three]
    have hg : ((code m D 3 : ℤ) - 1)^2 ≤ 4 := by
      have := code_le m D Nat.prime_three
      generalize code m D 3 = r at *
      interval_cases r <;> decide
    exact (mul_le_mul_of_nonneg_right hg (sq_nonneg _)).trans he
  · refine mul_le_mul (prime_three m D k hk) ?_ (sq_nonneg _) (by positivity)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb) with rfl | h'
    · simp [fourier_one]
    · linarith [(away_three m D b h' ht).1, sq_nonneg (fourier m D b)]

theorem square_exceptions (n : ℕ) :
    (n:ℤ) < fourier m D n ^ 2 ↔
      (n = 3 ∧ code m D 3 = 3) ∨ (n = 15 ∧ code m D 3 = 3 ∧ code m D 5 = 3) := by
  by_cases h3 : n = 3
  · subst n
    rw [fourier_prime m D Nat.prime_three]
    have := code_le m D Nat.prime_three
    generalize code m D 3 = r at *
    interval_cases r <;> norm_num
  by_cases h15 : n = 15
  · subst n
    rw [show 15 = (3:ℕ)*5 by decide, fourier_mul m D (by decide), fourier_prime m D Nat.prime_three,
      fourier_prime m D (by decide)]
    have h := code_le m D Nat.prime_three
    have := code_le m D (by decide : Nat.Prime 5)
    generalize code m D 3 = r at *
    generalize code m D 5 = s at *
    interval_cases r <;> interval_cases s <;> decide
  simp [h3,h15,not_lt.mpr (square_bound m D n h3 h15)]

theorem square_sharp (n : ℕ) : 3 * fourier m D n ^ 2 ≤ 4 * (n:ℤ) := by
  rcases le_or_gt (fourier m D n ^ 2) (n:ℤ) with h|h
  · linarith [sq_nonneg (fourier m D n)]
  rcases (square_exceptions m D n).mp h with ⟨rfl,h3⟩|⟨rfl,h3,h5⟩
  · rw [fourier_prime m D Nat.prime_three,h3]
    decide
  rw [show (15:ℕ) = 3*5 by decide, fourier_mul m D (by decide), fourier_prime m D Nat.prime_three,
    fourier_prime m D (by decide),h3,h5]
  decide

theorem square_sharp_eq {n : ℕ} (hn : 0 < n) :
    3 * fourier m D n ^ 2 = 4 * (n:ℤ) ↔ n = 3 ∧ code m D 3 = 3 := by
  constructor
  · intro h
    have h' : (n:ℤ) < fourier m D n ^ 2 := by omega
    rcases (square_exceptions m D n).mp h' with his | ⟨rfl,h3,h5⟩
    · exact his
    rw [show (15:ℕ) = 3*5 by decide, fourier_mul m D (by decide), fourier_prime m D Nat.prime_three,
      fourier_prime m D (by decide),h3,h5] at h
    norm_num at h
  · rintro ⟨rfl,h3⟩
    rw [fourier_prime m D Nat.prime_three,h3]
    decide

theorem sharp_example :
    let m : Parameter := ⟨15, by decide⟩
    Squarefree (Δ m) ∧ fourier m (Δ m) 3 = 2 ∧ fourier m (Δ m) 15 = 4 := by
  intro m
  have he : Δ m = -6071 := by rfl
  have h3 : code m (Δ m) 3 = 3 := by
    rw [code,dite_eq_left Nat.prime_three,he,ite_eq_right (by decide),ite_eq_right (by decide),rootsMod]
    decide +revert
  have h5 : code m (Δ m) 5 = 3 := by
    rw [code,dite_eq_left (by decide),he,ite_eq_right (by decide),ite_eq_right (by decide),rootsMod]
    decide +revert
  rw [show (15:ℕ) = 3*5 by decide, fourier_mul m (Δ m) (by decide),
    fourier_prime m (Δ m) Nat.prime_three, fourier_prime m (Δ m) (by decide),h3,h5,he]
  norm_num
  rw [← Int.squarefree_natAbs]
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 13 467)).mpr
    ⟨(by decide : Nat.Prime 13).squarefree,(by norm_num : Nat.Prime 467).squarefree⟩

open scoped Classical in
private theorem small_split {a : ℤ} (he : a ^ 2 * D = Δ m)
    (p : ℕ) [hp : Fact p.Prime] (hd : ∀ x : ZMod p, 4 - 27 * x^2 ≠ 0)
    (hr : ∀ y : ZMod p, (Finset.univ.filter fun x : ZMod p => x^3 - x - y = 0).card = 3 ↔ y = 0) :
    code m D p = 3 ↔ p ∣ m.val := by
  have hn : ¬ p ∣ (Δ m).natAbs := by
    rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,Δ]
    push_cast
    exact hd _
  have hn' : ¬ p ∣ D.natAbs := by
    intro h
    apply hn
    rw [← he,Int.natAbs_mul]
    exact dvd_mul_of_dvd_right h _
  rw [code,dite_eq_left hp.out,ite_eq_right hn',ite_eq_right hn,rootsMod,hr]
  exact ZMod.natCast_eq_zero_iff _ _

theorem square_exceptions_of_discr {a : ℤ} (he : a ^ 2 * D = Δ m) (n : ℕ) :
    (n:ℤ) < fourier m D n ^ 2 ↔ (n = 3 ∨ n = 15) ∧ n ∣ m.val := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [square_exceptions, small_split m D he 3 (by decide) (by decide +kernel),
    small_split m D he 5 (by decide) (by decide +kernel)]
  by_cases h3 : n = 3
  · subst n
    simp
  by_cases h15 : n = 15
  · subst n
    simp
    omega
  simp [h3,h15]

theorem square_sharp_of_discr {a : ℤ} (he : a ^ 2 * D = Δ m) {n : ℕ} (hn : 0 < n) :
    3 * fourier m D n ^ 2 = 4 * (n:ℤ) ↔ n = 3 ∧ 3 ∣ m.val := by
  rw [square_sharp_eq m D hn, small_split m D he 3 (by decide) (by decide +kernel)]

end
end Level23.Artin.CubicFamily
