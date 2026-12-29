module
public import Level23.Inert

/-!
For a prime split in the quadratic field of discriminant −23, the cubic
has either zero or three roots. A single root gives the other two by
dividing a square root of the discriminant by the derivative.
-/

@[expose] public section
namespace Level23

section Field
variable {K : Type*} [Field K]

/-- Over any field of characteristic different from 2 and 23, a root
and a square discriminant give a factorization into distinct linear factors. -/
theorem split_factorization (h2 : (2 : K) ≠ 0) (h23 : (-23 : K) ≠ 0)
    (hs : IsSquare (-23 : K)) {x : K} (hx : x^3 - x - 1 = 0) :
    ∃ y z : K, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∀ t : K, t^3 - t - 1 = (t-x)*(t-y)*(t-z) := by
  obtain ⟨d,hd⟩ := hs
  have hdisc : (4-3*x^2)*(3*x^2-1)^2 = -23 := by
    linear_combination -(27*x^3-27*x+27)*hx
  have hder : 3*x^2-1 ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero] at hdisc
    exact h23 hdisc.symm
  let w := d / (3*x^2-1)
  have hw : w^2 = 4-3*x^2 := by
    unfold w
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hder), hdisc, hd, sq]
  have hw0 : w ≠ 0 := by
    apply div_ne_zero _ hder
    intro he
    exact h23 (by simpa [he] using hd)
  let y := (w-x) / 2
  let z := -x-y
  have hsum : x+y+z = 0 := by unfold z; ring
  have hy : 2*y+x = w := by unfold y; field_simp; ring
  have hprod : y*z = x^2-1 := by
    rw [← hy] at hw
    apply mul_left_cancel₀ (mul_ne_zero h2 h2)
    linear_combination 4*y*hsum - hw
  have hder' : (x-y)*(x-z) = 3*x^2-1 := by
    linear_combination -x*hsum + hprod
  have hne := mul_ne_zero_iff.mp (hder'.symm ▸ hder : (x-y)*(x-z) ≠ 0)
  refine ⟨y,z,sub_ne_zero.mp hne.1,sub_ne_zero.mp hne.2,?_,?_⟩
  · intro he
    apply hw0
    linear_combination hsum - hy + he
  · intro t
    linear_combination t*(t-x)*hsum - (t-x)*hprod + hx

end Field

section Prime
variable {p : ℕ} [hp : Fact p.Prime]

theorem rootCount_zero_iff : rootCount p = 0 ↔ ¬ ∃ x : ZMod p, x^3 - x - 1 = 0 := by
  simp [rootCount, Finset.filter_eq_empty_iff]

theorem rootCount_two : rootCount 2 = 0 := by
  rw [rootCount_zero_iff]
  decide

/-- At split primes away from the discriminant, the existence of a single
root is equivalent to complete splitting. This includes the prime 2. -/
theorem split_three_iff (h23 : p ≠ 23) (hs : IsSquare (-23 : ZMod p)) :
    rootCount p = 3 ↔ ∃ x : ZMod p, x^3 - x - 1 = 0 := by
  constructor
  · intro hc
    by_contra hn
    rw [rootCount_zero_iff.mpr hn] at hc
    contradiction
  · intro hr
    by_cases h2 : p = 2
    · subst p
      exact False.elim (rootCount_zero_iff.mp rootCount_two hr)
    have nz (n : ℕ) (hn : n.Prime) (hne : p ≠ n) : (n : ZMod p) ≠ 0 :=
      fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp.out hn).mp ((ZMod.natCast_eq_zero_iff n p).mp h))
    have hz2 : (2 : ZMod p) ≠ 0 := by simpa using nz 2 (by decide) h2
    have hz23 : (-23 : ZMod p) ≠ 0 := by simpa using nz 23 (by decide) h23
    obtain ⟨x,hx⟩ := hr
    obtain ⟨y,z,hxy,hxz,hyz,hfac⟩ := split_factorization hz2 hz23 hs hx
    apply Finset.card_eq_three.mpr
    refine ⟨x,y,z,hxy,hxz,hyz,?_⟩
    ext t
    rw [Finset.mem_filter, hfac t]
    simp [mul_eq_zero, sub_eq_zero, or_assoc]

theorem split_rootCount (h23 : p ≠ 23) (hs : IsSquare (-23 : ZMod p)) :
    rootCount p = 0 ∨ rootCount p = 3 := by
  rw [rootCount_zero_iff, split_three_iff h23 hs]
  exact or_comm.mp (Classical.em _)

end Prime
end Level23
