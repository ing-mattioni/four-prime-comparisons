module
public import Level23.Class23Basis
public import Level23.AllPrimes

/-! Detect principal primes of residue degree one using cubic splitting. -/
@[expose] public section
open NumberField Ideal
open scoped nonZeroDivisors
namespace Level23.Artin.CubicInduction
noncomputable section

theorem principal_iff_form (I : (Ideal (𝓞 D))⁰) {p : ℕ} [hp : Fact p.Prime]
    (hn : I.val.absNorm = p) : ClassGroup.mk0 I = 1 ↔ Level23.Principal p := by
  rw [ClassGroup.mk0_eq_one_iff I.property, Submodule.isPrincipal_iff]
  constructor
  · rintro ⟨z, he⟩
    change I.val = Ideal.span {z} at he
    rw [he, absNorm_span_singleton] at hn
    obtain ⟨x,y,rfl⟩ := coords z
    rw [norm_formula] at hn
    have h : 0 ≤ x^2+x*y+6*y^2 := by nlinarith [sq_nonneg (2*x+y), sq_nonneg y]
    exact ⟨x,y,by omega⟩
  · rintro ⟨x,y,h⟩
    have hp' : Nat.Prime I.val.absNorm := hn.symm ▸ hp.out
    have hpi := isPrime_of_irreducible_absNorm (Nat.prime_iff.mp hp').irreducible
    have key (z : 𝓞 D) (hz : Algebra.norm ℤ z = (p : ℤ)) (hm : z ∈ I.val) :
        I.val = Ideal.span {z} := by
      obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I.val).mpr hm)
      have h' := congrArg Ideal.absNorm hJ
      rw [absNorm_span_singleton, hz, Int.natAbs_natCast, map_mul, hn] at h'
      have h1 : absNorm J = 1 := Nat.eq_of_mul_eq_mul_left hp.out.pos (h'.symm.trans (mul_one p).symm)
      rw [absNorm_eq_one_iff.mp h1, Ideal.mul_top] at hJ
      exact hJ.symm
    let u : 𝓞 D := x + y*w
    let v : 𝓞 D := x + y*(1-w)
    have hu : Algebra.norm ℤ u = (p : ℤ) := (norm_formula x y).trans h
    have hv : Algebra.norm ℤ v = (p : ℤ) := by
      rw [show v = ((↑(x+y) : 𝓞 D) + ↑(-y)*w) by unfold v; push_cast; ring,
        norm_formula, ← h]
      ring
    have huv : u*v = (p : 𝓞 D) := by
      have hh := congrArg (Int.castRingHom (𝓞 D)) h
      simp only [map_add, map_mul, map_pow, map_ofNat, map_natCast, Int.coe_castRingHom] at hh
      unfold u v
      linear_combination hh - (y : 𝓞 D)^2*w_eq
    have hm : u*v ∈ I.val := by rw [huv, ← hn]; exact absNorm_mem _
    rcases hpi.mem_or_mem hm with hm|hm
    · exact ⟨u, key u hu hm⟩
    · exact ⟨v, key v hv hm⟩

theorem principal_iff_rootCount (I : (Ideal (𝓞 D))⁰) {p : ℕ} [hp : Fact p.Prime]
    (hn : I.val.absNorm = p) (h23 : p ≠ 23) :
    ClassGroup.mk0 I = 1 ↔ Level23.rootCount p = 3 := by
  rw [principal_iff_form I hn]
  by_cases hs : IsSquare (-23 : ZMod p)
  · rw [split_three_iff h23 hs]
    exact ((split_comparison_iff h23 hs).mp (all_primes p)).symm
  · have hc := (inert_prime hs).1
    have he := all_primes p
    exact ⟨fun h => by have := e_principal h23 h; omega, fun h => by omega⟩

end
end Level23.Artin.CubicInduction
