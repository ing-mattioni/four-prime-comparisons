module

public import Level23.ClassicalPacket
public import Level23.ArtinInduced
public import Level23.ArtinCompletion

/-!
# Nonzero Hecke roots of the weight-one form

The double root at a completely split prime is counted twice. At the
ramified prime 23 the zero root is discarded, leaving a linear factor.
The remaining local parameters are sixth roots of unity.
-/

@[expose] public section

open Polynomial OMA.P_mo_398280_R1_H4
namespace Level23.Classical
noncomputable section

/-- The nonzero roots of the local Hecke polynomial, with multiplicities. -/
def roots (p : ℕ) : Multiset ℂ :=
  ((X ^ 2 - C (e p : ℂ) * X + C (character p)).roots).filter (· ≠ 0)

open Artin.CubicInduction in
theorem parameters (p : ℕ) (hp : p.Prime) :
    ∃ a b : ℂ, (e p : ℂ) = a + b ∧ character p = a * b ∧
      a ^ 6 = 1 ∧ (b = 0 ∨ b ^ 6 = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  change ∃ a b : ℂ, (e p : ℂ) = a + b ∧ (chi23Val p : ℂ) = a * b ∧ _
  rcases HeckeRelation.cubic_data p with ⟨_,he,hχ⟩ | ⟨_,he,hχ⟩ | ⟨_,he,hχ⟩ | ⟨_,he,hχ⟩
  · exact ⟨1,1,by norm_num [he,hχ]⟩
  · exact ⟨1,0,by norm_num [he,hχ]⟩
  · exact ⟨1,-1,by norm_num [he,hχ]⟩
  · have hz : z ^ 6 = 1 := by rw [show 6 = 3 * 2 by decide, pow_mul, z_primitive.pow_eq_one, one_pow]
    refine ⟨z,z^2,?_,?_,hz,Or.inr ?_⟩
    · norm_num [he]
      linear_combination -z_quad
    · rw [hχ, Int.cast_one, ← z_primitive.pow_eq_one]
      ring
    · rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]

theorem roots_pair (p : ℕ) {a b : ℂ} (hs : (e p : ℂ) = a + b)
    (hd : character p = a * b) :
    roots p = ({a,b} : Multiset ℂ).filter (· ≠ 0) := by
  have h : X ^ 2 - C (a+b) * X + C (a*b) =
      (({a,b} : Multiset ℂ).map fun t ↦ X - C t).prod := by
    simp
    ring
  rw [roots, hs, hd, h, roots_multiset_prod_X_sub_C]

private theorem filter_prod (s : Multiset ℂ) (x : ℂ) :
    ((s.filter (· ≠ 0)).map (fun a ↦ 1 - a * x)).prod =
      (s.map (fun a ↦ 1 - a * x)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : a = 0
    · subst a
      simp [ih]
    · simp [h,ih]

theorem product (p : ℕ) (hp : p.Prime) (x : ℂ) :
    ((roots p).map (fun a => 1 - a * x)).prod = primeDenom p x := by
  obtain ⟨a,b,hs,hd,_⟩ := parameters p hp
  rw [roots_pair p hs hd, filter_prod, primeDenom_eq, hs, show (chi23Val p : ℂ) = a * b from hd]
  simp
  ring

theorem algebraic (p : ℕ) (hp : p.Prime) :
    (∀ x ∈ roots p, x ^ 6 = 1) ∧ IsIntegral ℤ (e p : ℂ) := by
  refine ⟨?_, isIntegral_algebraMap (x := e p)⟩
  obtain ⟨a,b,hs,hd,ha,hb⟩ := parameters p hp
  rw [roots_pair p hs hd]
  intro x hx
  obtain ⟨hm,hne⟩ := Multiset.mem_filter.mp hx
  have hm' : x = a ∨ x = b := by simpa using hm
  rcases hm' with rfl|rfl
  · exact ha
  · exact hb.resolve_left hne

end
end Level23.Classical
