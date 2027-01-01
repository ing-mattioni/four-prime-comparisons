module
public import Level23.GeoPrimeTower

/-! The fundamental identity for the cubic field and its consequences
for the four possible products over prime ideals. -/
@[expose] public section
open NumberField Ideal Polynomial
open scoped Classical
namespace Level23.Artin.CubicFamily.Prime
noncomputable section

variable (m : Parameter) (p : ℕ) [hp : Fact p.Prime]

abbrev ef (I : Ideal (𝓞 (Geom.F m))) : ℕ := I.ramificationIdx ℤ * I.inertiaDeg ℤ

theorem degree_three :
    ∑ I ∈ IdealSieve.above (Geom.F m) p, ef m I = 3 := by
  let P := Ideal.span {(p : ℤ)}
  have : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let e : P.primesOver (𝓞 (Geom.F m)) ≃ IdealSieve.above (Geom.F m) p :=
    Equiv.subtypeEquivRight fun _ => IdealSieve.mem_above.symm
  let _ := Fintype.ofEquiv _ e.symm
  rw [← Finset.sum_coe_sort, ← Geom.finrank m, ← RingOfIntegers.rank,
    ← Ideal.sum_ramification_inertia_eq_finrank P]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

theorem positive {I} (hi : I ∈ IdealSieve.above (Geom.F m) p) : 0 < ef m I := by
  have := (IdealSieve.mem_above.mp hi).1
  exact mul_pos (I.ramificationIdx_pos ℤ) (I.inertiaDeg_pos ℤ)

theorem at_most_three {I} (hi : I ∈ IdealSieve.above (Geom.F m) p) : ef m I ≤ 3 := by
  rw [← degree_three m p]
  exact Finset.single_le_sum (f := ef m) (fun _ _ => Nat.zero_le _) hi

def primeProduct : ℤ[X] :=
  ∏ I ∈ IdealSieve.above (Geom.F m) p, (1 - X ^ I.inertiaDeg ℤ : ℤ[X])

theorem split_product (h : ∀ I ∈ IdealSieve.above (Geom.F m) p,
    I.ramificationIdx ℤ = 1 ∧ I.inertiaDeg ℤ = 1) :
    primeProduct m p = (1-X)^3 := by
  have h₁ : ∀ I ∈ IdealSieve.above (Geom.F m) p, ef m I = 1 := fun I hi => by
    rw [ef,(h I hi).1,(h I hi).2,one_mul]
  have hc := degree_three m p
  rw [Finset.sum_congr rfl h₁,Finset.sum_const,smul_eq_mul,mul_one] at hc
  have h₂ : ∀ I ∈ IdealSieve.above (Geom.F m) p, (1-X ^ I.inertiaDeg ℤ : ℤ[X]) = 1-X :=
    fun I hi => by rw [(h I hi).2,pow_one]
  rw [primeProduct,Finset.prod_congr rfl h₂,Finset.prod_const]
  simpa using congrArg (fun n : ℕ => (1-X : ℤ[X])^n) hc

theorem inert_product (h : ∀ I ∈ IdealSieve.above (Geom.F m) p,
    I.ramificationIdx ℤ = 1 ∧ I.inertiaDeg ℤ ≠ 1) :
    primeProduct m p = 1-X^3 := by
  have h₁ : ∀ I ∈ IdealSieve.above (Geom.F m) p, 2 ≤ ef m I := by
    intro I hi
    have := (IdealSieve.data_of_mem hi).2.1
    obtain ⟨he,hf⟩ := h I hi
    rw [ef,he,one_mul]
    omega
  have h₂ := Finset.sum_le_sum h₁
  rw [degree_three,Finset.sum_const,smul_eq_mul] at h₂
  have hc := degree_three m p
  have hne : (IdealSieve.above (Geom.F m) p).card ≠ 0 := by
    intro he
    simp [Finset.card_eq_zero.mp he] at hc
  obtain ⟨I,hi⟩ := Finset.card_eq_one.mp
    (show (IdealSieve.above (Geom.F m) p).card = 1 by omega)
  have he := (h I (by simp [hi])).1
  rw [hi,Finset.sum_singleton,ef,he,one_mul] at hc
  rw [primeProduct,hi,Finset.prod_singleton,hc]

theorem pair_product {I} (hi : I ∈ IdealSieve.above (Geom.F m) p) (h : ef m I = 2) :
    primeProduct m p = (1-X) * (1-X^I.inertiaDeg ℤ) := by
  let S := IdealSieve.above (Geom.F m) p
  have hs : ∑ J ∈ S.erase I, ef m J = 1 := by
    have hh := Finset.sum_erase_add _ (ef m) hi
    rw [degree_three,h] at hh
    exact Nat.add_right_cancel (hh.trans (by decide : 3 = 1+2))
  have hle : (S.erase I).card ≤ 1 := by
    rw [← hs,Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun J hj => positive m p (Finset.mem_of_mem_erase hj))
  have hne : (S.erase I).card ≠ 0 := fun h0 => by simp [Finset.card_eq_zero.mp h0] at hs
  obtain ⟨J,hJ⟩ := Finset.card_eq_one.mp (show (S.erase I).card = 1 by omega)
  rw [hJ,Finset.sum_singleton,ef] at hs
  have hf := Nat.eq_one_of_dvd_one (Dvd.intro _ ((mul_comm _ _).trans hs))
  unfold primeProduct
  rw [← Finset.prod_erase_mul _ _ hi]
  change (∏ J ∈ S.erase I, (1 - X ^ J.inertiaDeg ℤ : ℤ[X])) * _ = _
  rw [hJ,Finset.prod_singleton,hf,pow_one]

theorem ramified_product {I} (hi : I ∈ IdealSieve.above (Geom.F m) p)
    (h : I.ramificationIdx ℤ = 2) :
    primeProduct m p = (1-X)*(1-X) := by
  have ht := at_most_three m p hi
  rw [ef,h] at ht
  have hp := (IdealSieve.data_of_mem hi).2.1
  have hf : I.inertiaDeg ℤ = 1 := by omega
  rw [pair_product m p hi (by rw [ef,h,hf,mul_one]),hf,pow_one]

theorem mixed_product {I J} (hi : I ∈ IdealSieve.above (Geom.F m) p)
    (he : I.ramificationIdx ℤ = 1) (hf : I.inertiaDeg ℤ ≠ 1)
    (hj : J ∈ IdealSieve.above (Geom.F m) p) (h₁ : J.inertiaDeg ℤ = 1) :
    primeProduct m p = (1-X)*(1-X^2) := by
  have hn : J ≠ I := by rintro rfl; contradiction
  have ht := Finset.single_le_sum (f := ef m) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨hn,hj⟩)
  have heq := Finset.sum_erase_add _ (ef m) hi
  rw [degree_three,show ef m I = I.inertiaDeg ℤ by rw [ef,he,one_mul]] at heq
  have hp := (IdealSieve.data_of_mem hi).2.1
  have hq := positive m p hj
  have hi' : I.inertiaDeg ℤ = 2 := by omega
  rw [pair_product m p hi (by rw [ef,he,hi',one_mul]),hi']

end
end Level23.Artin.CubicFamily.Prime
