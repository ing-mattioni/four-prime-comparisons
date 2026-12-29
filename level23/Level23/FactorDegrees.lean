module
public import Level23.AllPositive

/-!
The local denominator for ideals counts each monic irreducible factor of
the reduced cubic just once. At 23 the two linear factors are distinct,
but one occurs twice in the cubic.
-/

@[expose] public section

open Polynomial UniqueFactorizationMonoid
open scoped Classical
namespace Level23

section
variable {k : Type*} [Field k]

private lemma divide_cubic {x : k} (hx : x^3 - x - 1 = 0) :
    (X^3 - X - 1 : k[X]) = (X - C x) * (X^2 + C x * X + C x^2 - 1) := by
  have he := congrArg (C : k →+* k[X]) hx
  simp only [map_sub, map_pow, map_one, map_zero] at he
  linear_combination he

private lemma factor_set [DecidableEq k] {x y z : k} (hx : x^3 - x - 1 = 0)
    (hs : x + y + z = 0) (hp : y * z = x^2 - 1) :
    (normalizedFactors (X^3 - X - 1 : k[X])).toFinset =
      {X - C x, X - C y, X - C z} := by
  have eq : X^2 + C x * X + C x^2 - 1 = (X - C y) * (X - C z) := by
    have h₁ := congrArg (C : k →+* k[X]) hs
    have h₂ := congrArg (C : k →+* k[X]) hp
    simp only [map_add, map_sub, map_pow, map_mul, map_one, map_zero] at h₁ h₂
    linear_combination X * h₁ - h₂
  rw [divide_cubic hx, eq, normalizedFactors_mul (X_sub_C_ne_zero x)
    (mul_ne_zero (X_sub_C_ne_zero y) (X_sub_C_ne_zero z)),
    normalizedFactors_mul (X_sub_C_ne_zero y) (X_sub_C_ne_zero z)]
  simp [normalizedFactors_irreducible (irreducible_X_sub_C _),
    (monic_X_sub_C _).normalize_eq_self]
  exact Finset.insert_comm _ _ _

private lemma pair_relation {x y : k} (hx : x^3 - x - 1 = 0) (hy : y^3 - y - 1 = 0)
    (hxy : x ≠ y) : x^2 + x*y + y^2 - 1 = 0 := by
  refine (mul_eq_zero.mp (show (x-y)*(x^2 + x*y + y^2 - 1) = 0 by
    linear_combination hx - hy)).resolve_left (sub_ne_zero.mpr hxy)

private lemma linear_ne {x y : k} (h : x ≠ y) : X - C x ≠ X - C y :=
  fun he ↦ h (C_injective (sub_right_injective he))

end

section
variable {p : ℕ} [Fact p.Prime]

private lemma split_factor_product (hr : rootCount p = 3) :
    (∏ Q ∈ (normalizedFactors (X^3 - X - 1 : (ZMod p)[X])).toFinset,
      (1 - X ^ Q.natDegree : ℤ[X])) = (1 - X) * (1 - X)^2 := by
  obtain ⟨x,y,z,hxy,hxz,hyz,hset⟩ := Finset.card_eq_three.mp hr
  have roots (t : ZMod p) (ht : t ∈ ({x,y,z} : Finset _)) : t^3 - t - 1 = 0 :=
    by rw [← hset] at ht; exact (Finset.mem_filter.mp ht).2
  have hx := roots x (by simp)
  have he := pair_relation hx (roots y (by simp)) hxy
  have he' := pair_relation hx (roots z (by simp)) hxz
  have hs : x + y + z = 0 := by
    refine (mul_eq_zero.mp (show (y-z)*(x+y+z) = 0 by
      linear_combination he - he')).resolve_left (sub_ne_zero.mpr hyz)
  have hp : y * z = x^2 - 1 := by linear_combination y * hs - he
  rw [factor_set hx hs hp, Finset.prod_insert (by simp [linear_ne hxy, linear_ne hxz]),
    Finset.prod_insert (by simp [linear_ne hyz]), Finset.prod_singleton]
  simp [sq]

private lemma nonsplit_factor_product (hs : ¬ IsSquare (-23 : ZMod p)) :
    (∏ Q ∈ (normalizedFactors (X^3 - X - 1 : (ZMod p)[X])).toFinset,
      (1 - X ^ Q.natDegree : ℤ[X])) = (1 - X) * (1 - X^2) := by
  obtain ⟨x,hx,_⟩ := unique_root hs
  let q := X^2 + C x * X + C x^2 - 1
  have hd : q.natDegree = 2 := by unfold q; compute_degree!
  have hi : Irreducible q := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [hd])
    intro y hy
    have he : x^2 + x*y + y^2 - 1 = 0 := by
      simpa [q, IsRoot, add_comm, add_left_comm, add_assoc] using hy
    apply hs
    refine ⟨(2*y+x)*(3*x^2-1), ?_⟩
    linear_combination -4*(3*x^2-1)^2 * he + (27*x^3-27*x+27)*hx
  have hn : X - C x ≠ normalize q := by
    intro he
    have := congrArg natDegree he
    simp [natDegree_normalize, hd] at this
  rw [divide_cubic hx, normalizedFactors_mul (X_sub_C_ne_zero x) hi.ne_zero,
    normalizedFactors_irreducible hi, normalizedFactors_irreducible (irreducible_X_sub_C _),
    (monic_X_sub_C _).normalize_eq_self, Multiset.toFinset_add]
  simp [hn, hd, natDegree_normalize]

private lemma irreducible_factor_product (hr : rootCount p = 0) :
    (∏ Q ∈ (normalizedFactors (X^3 - X - 1 : (ZMod p)[X])).toFinset,
      (1 - X ^ Q.natDegree : ℤ[X])) = (1 - X) * (1 + X + X^2) := by
  have hd : (X^3 - X - 1 : (ZMod p)[X]).natDegree = 3 := by compute_degree!
  have hi : Irreducible (X^3 - X - 1 : (ZMod p)[X]) := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [hd])
    intro x hx
    exact rootCount_zero_iff.mp hr ⟨x, by simpa [IsRoot] using hx⟩
  rw [normalizedFactors_irreducible hi]
  simp only [Multiset.toFinset_singleton, Finset.prod_singleton, natDegree_normalize, hd]
  ring

end

/-- Distinct irreducible factors, weighted by degree, give the zeta
denominator times the cubic Artin denominator at every rational prime. -/
theorem cubic_factors (p : ℕ) [Fact p.Prime] :
    (∏ Q ∈ (normalizedFactors (X^3 - X - 1 : (ZMod p)[X])).toFinset,
      (1 - X ^ Q.natDegree : ℤ[X])) = (1 - X) * cubicEuler p := by
  unfold cubicEuler
  by_cases hn : p = 23
  · subst p
    have hx : (3 : ZMod 23)^3 - 3 - 1 = 0 := by decide +revert
    have hs : (3 : ZMod 23) + 10 + 10 = 0 := by decide +revert
    have hp : (10 : ZMod 23) * 10 = 3^2 - 1 := by decide +revert
    have hn' : (3 : ZMod 23) ≠ 10 := by decide +revert
    rw [factor_set hx hs hp, ite_eq_left rfl]
    simp [linear_ne hn']
  rw [ite_eq_right hn]
  by_cases hs : IsSquare (-23 : ZMod p)
  · rcases split_rootCount hn hs with hr | hr
    · simpa [hr] using irreducible_factor_product hr
    · simpa [hr] using split_factor_product hr
  · simpa [(inert_prime hs).1] using nonsplit_factor_product hs

end Level23
