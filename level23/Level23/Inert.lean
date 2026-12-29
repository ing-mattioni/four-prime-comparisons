module
public import Level23.Identity

/-!
For nonsplit primes the cubic has one root and both theta coefficients vanish.
The cubic argument needs no reciprocity theorem. A rootless cubic generates
an odd degree extension. The norm brings a square root of the discriminant
back to the base field.
-/

@[expose] public section
open Polynomial OMA.P_mo_398280_R1_H4
namespace Level23

section Field
variable {K : Type*} [Field K]

theorem two_roots {x y : K} (hx : x^3 - x - 1 = 0)
    (hy : y^3 - y - 1 = 0) (hne : x ≠ y) : IsSquare (-23 : K) := by
  have h : x^2+x*y+y^2-1 = 0 := by
    refine (mul_eq_zero.mp (show (x-y)*(x^2+x*y+y^2-1) = 0 by
      linear_combination hx - hy)).resolve_left (sub_ne_zero.mpr hne)
  refine ⟨(2*y+x)*(3*x^2-1), ?_⟩
  linear_combination -4*(3*x^2-1)^2 * h + (27*x^3-27*x+27)*hx

theorem unique_root [Finite K] (h : ¬IsSquare (-23 : K)) :
    ∃! x : K, x^3 - x - 1 = 0 := by
  suffices hex : ∃ x : K, x^3 - x - 1 = 0 by
    obtain ⟨x,hx⟩ := hex
    exact ⟨x, hx, fun y hy ↦ Classical.byContradiction fun hn ↦ h (two_roots hy hx hn)⟩
  classical
  by_contra! hnr
  let f : K[X] := X^3-X-1
  have hd : f.natDegree = 3 := by unfold f; compute_degree!
  have hi : Irreducible f := by
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have hr := (mem_roots (show f ≠ 0 by intro h0; simp [h0] at hd)).mp hx
    exact hnr x (by simpa [f, Polynomial.IsRoot] using hr)
  let : Fact (Irreducible f) := ⟨hi⟩
  let L := AdjoinRoot f
  let : FiniteDimensional K L := (AdjoinRoot.powerBasis hi.ne_zero).finite
  let : Finite L := Module.finite_of_finite K
  let a : L := AdjoinRoot.root f
  have ha : a^3-a-1 = 0 := by
    have ht : aeval a f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa [f] using ht
  have ha' : a ∉ (⊥ : IntermediateField K L) := by
    rw [IntermediateField.mem_bot]
    rintro ⟨u,hu⟩
    exact hnr u ((algebraMap K L).injective (by simpa [hu] using ha))
  rw [IsGalois.mem_bot_iff_fixed] at ha'
  push Not at ha'
  obtain ⟨σ,hσ⟩ := ha'
  have hb : (σ a)^3-σ a-1 = 0 := by simpa using congrArg σ ha
  obtain ⟨d,hd'⟩ := two_roots hb ha hσ
  have hr : Module.finrank K L = 3 := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hi.ne_zero), AdjoinRoot.powerBasis_dim, hd]
  have hn := congrArg (Algebra.norm K : L →* K) (show algebraMap K L (-23) = d*d by
    rw [map_neg, map_ofNat]; exact hd')
  rw [Algebra.norm_algebraMap, hr, map_mul] at hn
  have nz : (-23 : K) ≠ 0 := by
    intro hz
    exact h (hz.symm ▸ (show IsSquare (0:K) from ⟨0, by simp⟩))
  apply h
  refine ⟨Algebra.norm K d / (-23), ?_⟩
  rw [div_mul_div_comm, ← hn]
  field_simp

end Field

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

/-- A representation of a prime by either primitive form would produce a
square root of -23. A common factor p in x and y is impossible. -/
theorem no_form (h : ¬IsSquare (-23 : ZMod p)) (a c x y : ℤ)
    (ha : a = 1 ∨ a = 2) (hd : a*c = 6) :
    a*x^2 + x*y + c*y^2 ≠ (p : ℤ) := by
  intro hr
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro ht
    apply h
    exact ⟨1,by linear_combination -12*ht⟩
  have ha' : (a : ZMod p) ≠ 0 := by
    rcases ha with rfl | rfl <;> norm_num [h2]
  have hz := congrArg (fun t : ℤ ↦ (t : ZMod p)) hr
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self] at hz
  have hy : (y : ZMod p) ≠ 0 := by
    intro hy
    have hx : (x : ZMod p) = 0 := by
      simpa [hy, ha'] using hz
    obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
    obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
    have hdv : (p:ℤ) ∣ 1 := by
      use a*u^2 + u*v + c*v^2
      apply mul_left_cancel₀ hn
      rw [hu,hv] at hr
      linear_combination -hr
    exact hp.out.not_dvd_one (by exact_mod_cast hdv)
  have hc := congrArg (fun t : ℤ ↦ (t : ZMod p)) hd
  norm_num at hc
  apply h
  refine ⟨(2*a*x+y : ZMod p)/y, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy hy)]
  linear_combination -4*(a : ZMod p)*hz + 4*(y : ZMod p)^2*hc

/-- Distinct roots in the residue field. -/
def rootCount (p : ℕ) [Fact p.Prime] : ℕ :=
  (Finset.univ.filter (fun x : ZMod p ↦ x^3-x-1=0)).card

theorem inert_prime (h : ¬IsSquare (-23 : ZMod p)) :
    rootCount p = 1 ∧ r1 p = 0 ∧ r2 p = 0 := by
  obtain ⟨x,hx,hu⟩ := unique_root h
  have hr : rootCount p = 1 := by
    apply Finset.card_eq_one.mpr
    refine ⟨x,?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu y, by rintro rfl; exact hx⟩
  have hn1 (z : ℤ × ℤ) : q1Int z ≠ ↑p := by
    simpa [q1Int] using no_form h 1 6 z.1 z.2 (by decide) (by decide)
  have hn2 (z : ℤ × ℤ) : q2Int z ≠ ↑p := by
    simpa [q2Int] using no_form h 2 3 z.1 z.2 (by decide) (by decide)
  refine ⟨hr, ?_, ?_⟩
  · simp [r1, hn1]
  · simp [r2, hn2]

theorem inert_correspondence (h : ¬IsSquare (-23 : ZMod p)) :
    e p = (rootCount p : ℤ) - 1 := by
  obtain ⟨hr,h₁,h₂⟩ := inert_prime h
  have hh := theta_eta_coeff p
  simp [b, h₁, h₂] at hh
  simpa [hr] using hh.symm

end Prime
end Level23
