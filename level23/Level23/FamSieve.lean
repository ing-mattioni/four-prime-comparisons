module
public import Level23.IdealSieve

/-! A weighted version of the norm sieve, with the full prime-to-p part.
The weight may take values in any commutative ring, including when
the ideal class character has a nontrivial kernel. -/
@[expose] public section
open NumberField PowerSeries Level23.IdealSieve
open scoped Classical
namespace Level23.Weighted
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {R : Type*} [CommRing R]
variable (w : Ideal (𝓞 K) →*₀ R)

def coefficient (n : ℕ) : R :=
  ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq n).toFinset, w I

theorem at_one : coefficient w 1 = 1 := by
  simp [coefficient, Ideal.absNorm_eq_one_iff]
  rw [← Ideal.one_eq_top, map_one]

theorem at_zero : coefficient w 0 = 0 := by
  have h : (Ideal.finite_setOfPred_absNorm_eq 0).toFinset = ({0} : Finset (Ideal (𝓞 K))) := by
    ext I
    simp [Ideal.absNorm_eq_zero_iff]
  rw [coefficient, h, Finset.sum_singleton, map_zero]

variable {p : ℕ} [hp : Fact p.Prime] {P : Ideal (𝓞 K)}

private def fibre (S : Finset (Ideal (𝓞 K))) (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Ideal.finite_setOfPred_absNorm_eq n).toFinset.filter fun I ↦ ∀ Q ∈ S, ¬ Q ∣ I

private theorem mem_fibre {S : Finset (Ideal (𝓞 K))} {n : ℕ} {I : Ideal (𝓞 K)} :
    I ∈ fibre S n ↔ Ideal.absNorm I = n ∧ ∀ Q ∈ S, ¬ Q ∣ I := by
  simp [fibre]

private theorem fibre_empty (n : ℕ) :
    (∑ I ∈ fibre (∅ : Finset (Ideal (𝓞 K))) n, w I) = coefficient w n := by
  simp [fibre, coefficient]

variable {m : ℕ} {S : Finset (Ideal (𝓞 K))}

private theorem fibre_insert (S : Finset (Ideal (𝓞 K))) (P : Ideal (𝓞 K)) (n : ℕ) :
    fibre (insert P S) n = (fibre S n).filter fun I ↦ ¬ P ∣ I := by
  ext
  simp [mem_fibre, and_left_comm, and_comm]

/-- Multiplication by P parametrizes the ideals eliminated in one step. -/
private theorem multiply_sum (hS : S ⊆ above K p) (hP : P ∈ above K p) (hPS : P ∉ S)
    (n : ℕ) :
    w P * (∑ I ∈ fibre S n, w I) =
      ∑ I ∈ ((fibre S (p ^ P.inertiaDeg ℤ * n)).filter fun I ↦ P ∣ I), w I := by
  rw [Finset.mul_sum]
  obtain ⟨hprime, _, hnorm⟩ := data_of_mem hP
  refine Finset.sum_bij (fun I _ ↦ P * I) ?_ ?_ ?_ (fun _ _ => (map_mul w _ _).symm)
  · intro I hI
    rw [Finset.mem_filter, mem_fibre]
    obtain ⟨hN,havoid⟩ := mem_fibre.mp hI
    refine ⟨⟨by rw [map_mul, hnorm, hN], ?_⟩, dvd_mul_right _ _⟩
    intro Q hQ hd
    have hq := (data_of_mem (hS hQ)).1
    rcases hq.dvd_or_dvd hd with h | h
    · have heq : Q = P := associated_iff_eq.mp (hq.associated_of_dvd hprime h)
      exact hPS (heq ▸ hQ)
    · exact havoid Q hQ h
  · intro I _ J _ h
    exact mul_left_cancel₀ hprime.ne_zero h
  · intro J hJ
    obtain ⟨hJ, I, rfl⟩ := Finset.mem_filter.mp hJ
    obtain ⟨he,havoid⟩ := mem_fibre.mp hJ
    rw [map_mul, hnorm] at he
    refine ⟨I, mem_fibre.mpr ⟨Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) he, ?_⟩, rfl⟩
    exact fun Q hQ hd ↦ havoid Q hQ (dvd_mul_of_dvd_right hd _)

private theorem le_of_dvd (hm : ¬ p ∣ m) (hP : P ∈ above K p)
    {k : ℕ} {I : Ideal (𝓞 K)} (hI : Ideal.absNorm I = p ^ k * m) (hd : P ∣ I) :
    P.inertiaDeg ℤ ≤ k := by
  have hn := map_dvd Ideal.absNorm hd
  rw [hI, (data_of_mem hP).2.2] at hn
  exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp
    (((hp.out.coprime_iff_not_dvd.mpr hm).pow_left _).dvd_of_dvd_mul_right hn)

private def series (S : Finset (Ideal (𝓞 K))) (p m : ℕ) : PowerSeries R :=
  mk fun k ↦ ∑ I ∈ fibre S (p ^ k * m), w I

private theorem remove_one (hm : ¬ p ∣ m) (hS : S ⊆ above K p)
    (hP : P ∈ above K p) (hPS : P ∉ S) :
    series w S p m * (1 - C (w P) * X ^ P.inertiaDeg ℤ) = series w (insert P S) p m := by
  ext k
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, coeff_mul_X_pow', coeff_mul_C]
  simp only [series, coeff_mk, fibre_insert]
  have h := Finset.sum_filter_add_sum_filter_not (fibre S (p ^ k * m)) (fun I ↦ P ∣ I) w
  split_ifs with hk
  · have hb := multiply_sum w hS hP hPS (p ^ (k - P.inertiaDeg ℤ) * m)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk] at hb
    rw [mul_comm _ (w P), hb, ← h, add_sub_cancel_left]
  · have he : ((fibre S (p ^ k * m)).filter fun I ↦ P ∣ I) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro I hI
      obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hI
      exact hk (le_of_dvd hm hP (mem_fibre.mp hi).1 hd)
    rw [he, Finset.sum_empty, zero_add] at h
    rw [sub_zero, h]

private theorem remove_set (hm : ¬ p ∣ m) (hS : S ⊆ above K p) :
    (mk fun k ↦ coefficient w (p ^ k * m)) * (∏ P ∈ S, (1 - C (w P) * X ^ P.inertiaDeg ℤ)) =
      series w S p m := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    ext k
    simp only [series, coeff_mk, fibre_empty]
  | @insert P S hPS ih =>
    obtain ⟨hP,hsub⟩ := Finset.insert_subset_iff.mp hS
    rw [Finset.prod_insert hPS, mul_left_comm, ih hsub, mul_comm, remove_one w hm hsub hP hPS]

/-- Local ideal-count identity with an arbitrary prime-to-p part.
No multiplicativity assumption on the norm fibres is needed. -/
theorem remove_all (hm : ¬ p ∣ m) :
    (mk fun k ↦ coefficient w (p ^ k * m)) *
      (∏ P ∈ above K p, (1 - C (w P) * X ^ P.inertiaDeg ℤ)) = C (coefficient w m) := by
  rw [remove_set w hm (Finset.Subset.refl _)]
  ext k
  rw [series, coeff_mk, coeff_C]
  cases k with
  | zero =>
    have he : fibre (above K p) m = fibre ∅ m := by
      ext I
      simp only [mem_fibre, Finset.notMem_empty, false_implies, implies_true, and_true]
      refine ⟨And.left, fun hn ↦ ⟨hn, ?_⟩⟩
      intro P hP hd
      have hk := le_of_dvd hm hP (k := 0) (by simpa using hn) hd
      exact (Nat.not_lt_of_ge hk) (data_of_mem hP).2.1
    rw [pow_zero, one_mul, he, fibre_empty, ite_eq_left rfl]
  | succ k =>
    have he : fibre (above K p) (p ^ (k + 1) * m) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro I hI
      obtain ⟨hn,havoid⟩ := mem_fibre.mp hI
      have hd : p ∣ Ideal.absNorm I := hn.symm ▸
        dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero k)) _
      obtain ⟨P,hP,hunder,hdP⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp.out I hd
      exact havoid P (mem_above.mpr ⟨hP.isPrime, ⟨hunder.symm⟩⟩) hdP
    simp [he]

end
end Level23.Weighted
