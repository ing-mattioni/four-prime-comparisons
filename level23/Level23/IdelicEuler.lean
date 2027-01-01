module
public import Level23.IdelicOrientation
public import Level23.Class23Split
public import Level23.PrimeProduct

/-!
# Euler factors of the two unramified Hecke characters of level 23

At every rational prime we exhaust its entire set of places in D and
evaluate both characters at local uniformizers. Their grouped Hecke
factors agree with the Euler polynomials of the eta product.
-/
@[expose] public section
open NumberField Ideal OMA.P_mo_398280_R1_H4
open scoped nonZeroDivisors Classical
namespace Level23.Artin.CubicInduction
noncomputable section

abbrev FinitePlaceD := Idelic.Place D

def below (U : FinitePlaceD) : Nat.Primes :=
  ⟨(U.asIdeal.under ℤ).absNorm, Nat.absNorm_under_prime U.asIdeal⟩

theorem below_eq (U : FinitePlaceD) (p : Nat.Primes) : below U = p ↔
    Ideal.span {(p.val : 𝓞 D)} ≤ U.asIdeal := by
  rw [span_singleton_le_iff_mem, ← Int.cast_natCast, Int.cast_mem_ideal_iff, Int.natCast_dvd_natCast]
  exact Subtype.ext_iff.trans (Nat.prime_dvd_prime_iff_eq (below U).property p.property).symm

theorem place_le (U V : FinitePlaceD) : U.asIdeal ≤ V.asIdeal ↔ U = V := by
  refine ⟨fun h => ?_,fun h => h ▸ le_rfl⟩
  exact IsDedekindDomain.HeightOneSpectrum.ext
    ((U.isPrime.isMaximal U.ne_bot).eq_of_le V.isPrime.ne_top h)

def primePlace (I : (Ideal (𝓞 D))⁰) (hi : I.val.IsPrime) : FinitePlaceD :=
  ⟨I.val,hi,nonZeroDivisors.coe_ne_zero I⟩

theorem decomposition (p : Nat.Primes) :
    (chi23Val p.val = -1 ∧ ∃ U : FinitePlaceD, (∀ W, below W = p ↔ U = W) ∧
      U.asIdeal.absNorm = p.val^2 ∧ U.asIdeal = Ideal.span {(p.val : 𝓞 D)}) ∨
    (p.val = 23 ∧ ∃ U : FinitePlaceD, (∀ W, below W = p ↔ U = W) ∧
      U.asIdeal.absNorm = p.val ∧ U.asIdeal^2 = Ideal.span {(p.val : 𝓞 D)}) ∨
    (chi23Val p.val = 1 ∧ ∃ U V : FinitePlaceD, U ≠ V ∧
      (∀ W, below W = p ↔ U = W ∨ V = W) ∧
      U.asIdeal.absNorm = p.val ∧ V.asIdeal.absNorm = p.val ∧
      U.asIdeal * V.asIdeal = Ideal.span {(p.val : 𝓞 D)}) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  rcases splitting23 p.val with ⟨h,I,hi,hn,he⟩|⟨h,I,hi,hn,he⟩|⟨h,I,J,hh,hi,hj,hn,hm,he⟩
  · refine .inl ⟨h,primePlace I hi,?_,hn,he⟩
    intro W
    rw [below_eq, ← he]
    exact place_le (primePlace I hi) W
  · refine .inr (.inl ⟨h,primePlace I hi,?_,hn,he⟩)
    intro W
    rw [below_eq, ← he, sq, W.isPrime.mul_le, or_self]
    exact place_le (primePlace I hi) W
  · refine .inr (.inr ⟨h,primePlace I hi,primePlace J hj,
      fun h => hh (Subtype.ext (congrArg (fun U : FinitePlaceD => U.asIdeal) h)),?_,hn,hm,he⟩)
    intro W
    rw [below_eq, ← he, W.isPrime.mul_le, ← place_le, ← place_le]
    rfl

theorem fiber_size (p : Nat.Primes) :
    ∃ S : Finset FinitePlaceD, (∀ W, W ∈ S ↔ below W = p) ∧ S.card ≤ 2 := by
  rcases decomposition p with ⟨_,U,he,_⟩|⟨_,U,he,_⟩|⟨_,U,V,hne,he,_⟩
  · exact ⟨{U},fun W => by rw [he,Finset.mem_singleton,eq_comm],by simp⟩
  · exact ⟨{U},fun W => by rw [he,Finset.mem_singleton,eq_comm],by simp⟩
  · exact ⟨{U,V},fun W => by rw [he,Finset.mem_insert,Finset.mem_singleton,eq_comm,eq_comm (a := W)],
      by simp [hne]⟩

def above (p : Nat.Primes) : Finset FinitePlaceD := (fiber_size p).choose

theorem mem_above (p : Nat.Primes) (W : FinitePlaceD) : W ∈ above p ↔ below W = p :=
  (fiber_size p).choose_spec.1 W

theorem card_above (p : Nat.Primes) : (above p).card ≤ 2 := (fiber_size p).choose_spec.2

theorem above_single {p : Nat.Primes} {U : FinitePlaceD} (he : ∀ W, below W = p ↔ U = W) :
    above p = {U} := by
  ext W
  rw [mem_above, he, Finset.mem_singleton, eq_comm]

theorem above_double {p : Nat.Primes} {U V : FinitePlaceD}
    (he : ∀ W, below W = p ↔ U = W ∨ V = W) : above p = {U,V} := by
  ext W
  rw [mem_above, he, Finset.mem_insert, Finset.mem_singleton, eq_comm, eq_comm (a := V)]

def UClass (U : FinitePlaceD) : Cl := ClassGroup.mk0 (Idelic.prime D U)

theorem UClass_three (U : FinitePlaceD) : UClass U ^ 3 = 1 := by
  rw [← class_card]
  exact pow_card_eq_one'

theorem UClass_span {p : ℕ} (U : FinitePlaceD) (he : U.asIdeal = Ideal.span {(p : 𝓞 D)}) :
    UClass U = 1 := by
  rw [UClass, ClassGroup.mk0_eq_one_iff]
  exact ⟨⟨↑p,he⟩⟩

theorem UClass_pair (p : Nat.Primes) (U V : FinitePlaceD)
    (he : U.asIdeal * V.asIdeal = Ideal.span {(p.val : 𝓞 D)}) : UClass U * UClass V = 1 := by
  unfold UClass
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  exact ⟨⟨↑p.val,he⟩⟩

theorem UClass_ramified (p : Nat.Primes) (U : FinitePlaceD)
    (he : U.asIdeal^2 = Ideal.span {(p.val : 𝓞 D)}) : UClass U = 1 := by
  have hh := UClass_pair p U U ((sq _).symm.trans he)
  have hc := UClass_three U
  rwa [pow_succ, sq, hh, one_mul] at hc

theorem chi_split_nontrivial (ψ : Cl →* ℂ) (hin : Function.Injective ψ) (U V : FinitePlaceD)
    (hU : UClass U ≠ 1) (hm : UClass U * UClass V = 1) (x : ℂ) :
    (1 - ψ (UClass U) * x) * (1 - ψ (UClass V) * x) = 1 + x + x^2 := by
  have hn : ψ (UClass U) ≠ 1 := fun h => hU (hin (h.trans ψ.map_one.symm))
  have hc : ψ (UClass U)^3 = 1 := by rw [← map_pow, UClass_three, map_one]
  have hq : ψ (UClass U)^2 + ψ (UClass U) + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hc
  have hv : ψ (UClass V) = ψ (UClass U)^2 := by
    rw [← map_pow]
    apply congrArg ψ
    apply mul_left_cancel (a := UClass U)
    rw [hm, ← pow_succ', UClass_three]
  rw [hv]
  linear_combination (x^2) * hc - x * hq

theorem chi_split (ψ : Cl →* ℂ) (hin : Function.Injective ψ)
    (p : Nat.Primes) (U V : FinitePlaceD) (hn : U.asIdeal.absNorm = p.val)
    (hm : UClass U * UClass V = 1) (hχ : chi23Val p.val = 1) (x : ℂ) :
    (1 - ψ (UClass U) * x) * (1 - ψ (UClass V) * x) = primeDenom p.val x := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have hp : p.val ≠ 23 := fun h => (by rw [h] at hχ; exact (by decide : chi23Val ((23:ℕ) : ZMod 23) ≠ 1) hχ)
  have hs := square_of_norm_prime U.asIdeal hn
  have hc : UClass U = 1 ↔ rootCount p.val = 3 :=
    principal_iff_rootCount (Idelic.prime D U) hn hp
  rw [primeDenom, euler_eq, cubicEuler, ite_eq_right hp]
  by_cases h : rootCount p.val = 3
  · have hu := hc.mpr h
    rw [hu, one_mul] at hm
    simp [h, hu, hm, sq]
  · have hr : rootCount p.val ≠ 1 := by rcases split_rootCount hp hs with hg|hg <;> omega
    rw [chi_split_nontrivial ψ hin U V (mt hc.mp h) hm]
    simp [h,hr]

theorem chi_inert (ψ : Cl →* ℂ) (p : Nat.Primes) (hχ : chi23Val p.val = -1) (s : ℂ) :
    1 - ψ 1 * (((p.val ^ 2 : ℕ) : ℂ) ^ (-s)) =
      primeDenom p.val ((p.val : ℂ) ^ (-s)) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have hp : p.val ≠ 23 := fun h => (by
    rw [h] at hχ
    exact (by decide : chi23Val ((23:ℕ) : ZMod 23) ≠ -1) hχ)
  have hs : ¬ IsSquare (-23 : ZMod p.val) := by
    intro hs
    rw [character_iff hp, ite_eq_left hs] at hχ
    norm_num at hχ
  rw [map_one, one_mul, primeDenom, euler_eq, cubicEuler, ite_eq_right hp,
    (inert_prime hs).1, sq, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  simp [sq]

theorem class_euler (ψ : Cl →* ℂ) (hin : Function.Injective ψ) (p : Nat.Primes) (s : ℂ) :
    (∏ U ∈ above p, (1 - ψ (UClass U) * (U.asIdeal.absNorm : ℂ) ^ (-s))) =
      primeDenom p.val ((p.val : ℂ) ^ (-s)) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  rcases decomposition p with ⟨h,U,he,hn,hi⟩|⟨h,U,he,hn,hi⟩|⟨h,U,V,hne,he,hn,hm,hi⟩
  · rw [above_single he, Finset.prod_singleton, UClass_span U hi, hn, chi_inert ψ p h]
  · rw [above_single he, Finset.prod_singleton, UClass_ramified p U hi, hn,
      primeDenom, euler_eq, cubicEuler, ite_eq_left h]
    simp
  · rw [above_double he, Finset.prod_pair hne, hn, hm]
    exact chi_split ψ hin p U V hn (UClass_pair p U V hi) h _

def frobValue (ξ : Idelic.C D →ₜ* ℂ) (U : FinitePlaceD) : ℂ :=
  ξ (IdeleClassGroup.ofAdicCompletion (𝓞 D) D U (Idelic.exists_uniformizer D U).choose)

theorem frobValue_class (ψ : Cl →* ℂ) (U : FinitePlaceD) :
    frobValue (Idelic.classCharacter D ψ) U = ψ (UClass U) :=
  Idelic.classCharacter_uniformizer D ψ U _ (Idelic.exists_uniformizer D U).choose_spec

theorem frobValue_independent {ξ : Idelic.C D →ₜ* ℂ} (hξ : Idelic.Unramified D ξ)
    (U : FinitePlaceD) (π : (U.adicCompletion D)ˣ)
    (hπ : Valued.v π.val = WithZero.exp (-1 : ℤ)) :
    frobValue ξ U = ξ (IdeleClassGroup.ofAdicCompletion (𝓞 D) D U π) := by
  obtain ⟨ψ,rfl⟩ := Idelic.exists_classCharacter D hξ
  exact (frobValue_class ψ U).trans (Idelic.classCharacter_uniformizer D ψ U π hπ).symm

theorem faithful_of_ne {ψ : Cl →* ℂ} (h : ψ ≠ 1) : Function.Injective ψ := by
  have hu : ψ (ClassGroup.mk0 P) ≠ 1 := by
    intro hh
    apply h
    apply MonoidHom.ext
    intro c
    rcases class_cases c with rfl|rfl|rfl
    · exact map_one _
    · exact hh
    · have ht := congrArg ψ (mul_inv_cancel (ClassGroup.mk0 P))
      rw [map_mul, hh, one_mul, map_one] at ht
      exact ht
  intro x y he
  have hh : ψ (x*y⁻¹) = 1 := by rw [map_mul, he, ← map_mul, mul_inv_cancel, map_one]
  rcases class_cases (x*y⁻¹) with hc|hc|hc
  · exact mul_inv_eq_one.mp hc
  · exact (hu (hc ▸ hh)).elim
  · rw [hc] at hh
    have ht := congrArg ψ (mul_inv_cancel (ClassGroup.mk0 P))
    rw [map_mul, hh, mul_one, map_one] at ht
    exact (hu ht).elim

theorem hecke_euler {ξ : Idelic.C D →ₜ* ℂ} (hξ : Idelic.Unramified D ξ) (hne : ξ ≠ 1)
    (p : Nat.Primes) (s : ℂ) :
    (∏ U ∈ above p, (1 - frobValue ξ U * (U.asIdeal.absNorm : ℂ) ^ (-s))) =
      primeDenom p.val ((p.val : ℂ) ^ (-s)) := by
  obtain ⟨ψ,rfl⟩ := Idelic.exists_classCharacter D hξ
  simp_rw [frobValue_class]
  exact class_euler ψ (faithful_of_ne (fun h => hne (by rw [h,map_one]))) p s

end
end Level23.Artin.CubicInduction
