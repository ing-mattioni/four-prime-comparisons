module
public import Level23.FamLocalBase

/-! Quadratic primes via the fundamental identity ∑ e f = 2.
No assumption on the discriminant of a defining polynomial is needed. -/
@[expose] public section
open NumberField Ideal
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section

section Quadratic
variable {K : Type} [Field K] [NumberField K]
variable (hk : Module.finrank ℚ K = 2) (p : ℕ) [hp : Fact p.Prime]

include hk in
theorem degree_two_sum :
    ∑ I ∈ IdealSieve.above K p, I.ramificationIdx ℤ * I.inertiaDeg ℤ = 2 := by
  let P := Ideal.span {(p : ℤ)}
  have : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let e : P.primesOver (𝓞 K) ≃ IdealSieve.above K p :=
    Equiv.subtypeEquivRight fun _ => IdealSieve.mem_above.symm
  let _ := Fintype.ofEquiv _ e.symm
  rw [← Finset.sum_coe_sort, ← hk, ← RingOfIntegers.rank,
    ← Ideal.sum_ramification_inertia_eq_finrank P]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

include hk in
private theorem eq_span_of_norm {I : Ideal (𝓞 K)} (hn : I.absNorm = p^2)
    (hle : Ideal.span {(p : 𝓞 K)} ≤ I) : I = Ideal.span {(p : 𝓞 K)} := by
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have he := congrArg Ideal.absNorm hJ
  rw [absNorm_span_natCast, RingOfIntegers.rank, hk, map_mul, hn] at he
  have he' := Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos 2) (he.symm.trans (mul_one _).symm)
  rw [absNorm_eq_one_iff.mp he',Ideal.mul_top] at hJ
  exact hJ.symm

private theorem span_le_above {I : Ideal (𝓞 K)} (hi : I ∈ IdealSieve.above K p) :
    Ideal.span {(p : 𝓞 K)} ≤ I := by
  have : I.LiesOver (Ideal.span {(p : ℤ)}) := (IdealSieve.mem_above.mp hi).2
  have he := Ideal.map_le_of_le_comap (I.over_def (Ideal.span {(p : ℤ)})).le
  simpa [Ideal.map_span] using he

include hk in
theorem quadratic_above :
    (∃ I : Ideal (𝓞 K), IdealSieve.above K p = {I} ∧ I.ramificationIdx ℤ = 2 ∧
        I.inertiaDeg ℤ = 1) ∨
    (∃ I : Ideal (𝓞 K), IdealSieve.above K p = {I} ∧ I.ramificationIdx ℤ = 1 ∧
        I.inertiaDeg ℤ = 2 ∧ I = Ideal.span {(p : 𝓞 K)}) ∨
    (∃ I J : Ideal (𝓞 K), IdealSieve.above K p = {I,J} ∧ I ≠ J ∧ I.ramificationIdx ℤ = 1 ∧
        I.inertiaDeg ℤ = 1 ∧ J.inertiaDeg ℤ = 1 ∧ I * J = Ideal.span {(p : 𝓞 K)}) := by
  have := Int.ideal_span_isMaximal_of_prime p
  have hf := degree_two_sum hk p
  have hpos (I) (hi : I ∈ IdealSieve.above K p) :
      0 < I.ramificationIdx ℤ * I.inertiaDeg ℤ := by
    have := (IdealSieve.mem_above.mp hi).1
    exact mul_pos (I.ramificationIdx_pos ℤ) (I.inertiaDeg_pos ℤ)
  have hc : (IdealSieve.above K p).card ≤ 2 := by
    rw [← hf, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hpos
  have hn : (IdealSieve.above K p).card ≠ 0 := by
    intro h
    simp [Finset.card_eq_zero.mp h] at hf
  rcases (show (IdealSieve.above K p).card = 1 ∨ (IdealSieve.above K p).card = 2 by omega) with h|h
  · obtain ⟨I,hi⟩ := Finset.card_eq_one.mp h
    rw [hi, Finset.sum_singleton] at hf
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp (Dvd.intro _ hf) with he|he
    · have hI : I ∈ IdealSieve.above K p := by simp [hi]
      rw [he, one_mul] at hf
      exact .inr (.inl ⟨I,hi,he,hf,eq_span_of_norm hk p
        ((IdealSieve.data_of_mem hI).2.2.trans (by rw [hf])) (span_le_above p hI)⟩)
    · rw [he] at hf
      exact .inl ⟨I,hi,he,by omega⟩
  · obtain ⟨I,J,hij,he⟩ := Finset.card_eq_two.mp h
    have hI : I ∈ IdealSieve.above K p := by simp [he]
    have hJ : J ∈ IdealSieve.above K p := by simp [he]
    rw [he,Finset.sum_pair hij] at hf
    have hi := hpos I hI
    have hj := hpos J hJ
    have hI1 : I.ramificationIdx ℤ * I.inertiaDeg ℤ = 1 := by omega
    have ie := Nat.eq_one_of_dvd_one (Dvd.intro _ hI1)
    have iF := Nat.eq_one_of_dvd_one (Dvd.intro _ ((mul_comm _ _).trans hI1))
    have hJ1 : J.ramificationIdx ℤ * J.inertiaDeg ℤ = 1 := by omega
    have jF := Nat.eq_one_of_dvd_one (Dvd.intro _ ((mul_comm _ _).trans hJ1))
    refine .inr (.inr ⟨I,J,he,hij,ie,iF,jF,eq_span_of_norm hk p ?_ ?_⟩)
    · rw [map_mul,(IdealSieve.data_of_mem hI).2.2,(IdealSieve.data_of_mem hJ).2.2,iF,jF,
        pow_one,sq]
    · have : I.IsMaximal := Ideal.primesOver.isMaximal ⟨I,IdealSieve.mem_above.mp hI⟩
      have : J.IsMaximal := Ideal.primesOver.isMaximal ⟨J,IdealSieve.mem_above.mp hJ⟩
      rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_of_isMaximal hij)]
      exact le_inf (span_le_above p hI) (span_le_above p hJ)

end Quadratic
end
end Level23.Artin.CubicFamily
