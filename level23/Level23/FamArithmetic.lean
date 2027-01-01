module
public import Level23.DivisorBound
public import Level23.IndexEuler
public import Level23.Inertia

/-!
Weight one coefficients derived from the corrected decomposition type, including
the primes of the nonmaximal order. No class field theory is used here.
-/
@[expose] public section
open NumberField Polynomial
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section

variable (m : Parameter) (D : ℤ)

/-- Codes 0,1,2,3 stand for a three-cycle, transposition, ramification
and complete splitting. Repeated reduction alone does not imply code 2. -/
def code (p : ℕ) : ℕ :=
  if h : p.Prime then
    if p ∣ D.natAbs then 2 else
    if p ∣ (Δ m).natAbs then
      if IsSquare (D : ZMod p) then 3 else 1
    else @rootsMod m p ⟨h⟩
  else 0

def detTerm (p : ℕ) : ℤ :=
  if code m D p = 2 then 0 else if code m D p = 1 then -1 else 1

def fourier (n : ℕ) : ℤ :=
  if n = 0 then 0 else n.factorization.prod (fun p k => localTerm (code m D p) k)

theorem fourier_zero : fourier m D 0 = 0 := by simp [fourier]
theorem fourier_one : fourier m D 1 = 1 := by simp [fourier]

theorem fourier_prod {n : ℕ} (hn : n ≠ 0) :
    fourier m D n = ∏ p ∈ n.primeFactors, localTerm (code m D p) (n.factorization p) := by
  rw [fourier, ite_eq_right hn, Nat.prod_factorization_eq_prod_primeFactors]

theorem fourier_mul {x y : ℕ} (h : x.Coprime y) :
    fourier m D (x*y) = fourier m D x * fourier m D y := by
  by_cases hx : x = 0
  · simp [hx,fourier_zero]
  by_cases hy : y = 0
  · simp [hy,fourier_zero]
  rw [fourier,fourier,fourier,ite_eq_right (mul_ne_zero hx hy), ite_eq_right hx, ite_eq_right hy,
    Nat.factorization_mul_of_coprime h, Finsupp.prod_add_index_of_disjoint h.disjoint_primeFactors]

theorem fourier_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    fourier m D (p ^ k) = localTerm (code m D p) k := by
  rw [fourier,ite_eq_right (pow_ne_zero _ hp.ne_zero),hp.factorization_pow,
    Finsupp.prod_single_index]
  simp [localTerm]

theorem good_types (p : ℕ) [Fact p.Prime] (h : ¬ p ∣ (Δ m).natAbs) :
    rootsMod m p = 0 ∨ rootsMod m p = 1 ∨ rootsMod m p = 3 := by
  obtain ⟨Q,hQ,hp,g,hg⟩ := exists_prime_frob (K := L m) p
  rw [← frob_root_count m p h Q hg]
  have aux : ∀ s : Equiv.Perm (Fin 3),
      let n := (Finset.univ.filter (fun i => s i = i)).card
      n = 0 ∨ n = 1 ∨ n = 3 := by decide +kernel
  exact aux _

theorem code_le {p : ℕ} (hp : p.Prime) : code m D p ≤ 3 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [code,dite_eq_left hp]
  split_ifs with h h' <;> first | decide | have := good_types m p h'; omega

theorem fourier_prime {p : ℕ} (hp : p.Prime) :
    fourier m D p = (code m D p : ℤ) - 1 := by
  have h := fourier_power m D hp 1
  rw [pow_one] at h
  rw [h]
  have := code_le m D hp
  generalize code m D p = r at *
  interval_cases r <;> decide

theorem euler_formula (p : ℕ) [hp : Fact p.Prime] :
    explicitEuler m D p = 1 - C (fourier m D p) * X + C (detTerm m D p) * X ^ 2 := by
  rw [fourier_prime m D hp.out, detTerm, code, dite_eq_left hp.out, explicitEuler]
  by_cases hd : p ∣ D.natAbs
  · norm_num [hd]
  by_cases ha : p ∣ (Δ m).natAbs
  · by_cases hi : IsSquare (D : ZMod p) <;> norm_num [hd, ha, hi] <;> ring
  rcases good_types m p ha with h|h|h <;> norm_num [hd,ha,rootEuler,h]

theorem det_zero (p : ℕ) [hp : Fact p.Prime] :
    detTerm m D p = 0 ↔ p ∣ D.natAbs := by
  rw [detTerm,code,dite_eq_left hp.out]
  by_cases hd : p ∣ D.natAbs
  · simp [hd]
  by_cases ha : p ∣ (Δ m).natAbs
  · by_cases hi : IsSquare (D : ZMod p) <;> simp [hd,ha,hi]
  rcases good_types m p ha with h|h|h <;> simp [hd,ha,h]

theorem recurrence {p : ℕ} (hp : p.Prime) (k : ℕ) :
    fourier m D (p^(k+2)) =
      fourier m D p * fourier m D (p^(k+1)) - detTerm m D p * fourier m D (p^k) := by
  simp only [fourier_power m D hp, fourier_prime m D hp,detTerm]
  have h := code_le m D hp
  generalize code m D p = r at *
  interval_cases r <;> simp [localTerm] <;> omega

theorem fourier_law : HeckeLaw Nat.Prime (fourier m D) (detTerm m D) := by
  intro p hp n
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd]
    by_cases hn : n = 0
    · simp [hn, fourier_zero]
    have hn' := Nat.ordProj_mul_ordCompl_eq_self n p
    have hc := Nat.coprime_ordCompl hp hn
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (hp.factorization_pos_of_dvd hn hd).ne'
    generalize ordCompl[p] n = a at hc hn'
    rw [hk] at hn'
    have hdiv : p^(k+1) * a / p = p^k * a := by rw [pow_succ', mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
    rw [← hn', hdiv, ← mul_assoc, ← pow_succ', fourier_mul m D (hc.pow_left _),
      fourier_mul m D (hc.pow_left _),
      fourier_mul m D (hc.pow_left _),
      recurrence m D hp k]
    ring
  · rw [ite_eq_right hd, add_zero, fourier_mul m D (hp.coprime_iff_not_dvd.mpr hd)]

theorem estimate (n : ℕ) : |fourier m D n| ≤ (n.divisors.card : ℤ) := by
  by_cases hn : n = 0
  · simp [hn,fourier_zero]
  rw [fourier_prod m D hn,Nat.card_divisors hn, Finset.abs_prod,Nat.cast_prod]
  simp only [Nat.cast_add,Nat.cast_one]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_localTerm_le _ _)

end
end Level23.Artin.CubicFamily
