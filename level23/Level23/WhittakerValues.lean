module
public import Level23.AutomorphicWhittaker

/-!
The rational diagonal values of the Whittaker generator, including the
vanishing at nonintegral and negative indices.
-/
@[expose] public section
open MeasureTheory UpperHalfPlane
open scoped ComplexConjugate
namespace Level23.Adelic.Automorphic
noncomputable section

def sectionAt (z : ℍ) := join (z.toSL2R : G ℝ) 1
def indexAt (q : ℚˣ) (z : ℍ) : ℂ :=
  model generator (diagonal (scale q 1) * sectionAt z)

theorem index_integral (q : ℚˣ) (z : ℍ) :
    indexAt q z = ∫ a, along (sectionAt z) a * conj (frequency q a) ∂μ := by
  simp_rw [frequency_scale]
  rw [indexAt,model_apply,map_mul]
  refine Eq.trans (rational_twist_explicit q (scaleA q) (scale_apply q)
    (action (sectionAt z) generator)).symm ?_
  change (∫ a, period 1 (regular (sectionAt z) lift) a *
    conj (additive 1 (scaleA q a)) ∂μ) = _
  rw [period_translate,one_mul]

theorem frequency_int (n : ℤ) (a : CircleA) :
    frequency n a = additive n a := by
  obtain ⟨x,hx,rfl⟩ := integral_representative a
  have he : inj (n : ℚ) = (n : A) := map_intCast (algebraMap ℚ A) n
  have hi : ((n : A) * x).2 ∈ integers :=
    integers.mul_mem (show ((n : A).2) ∈ integers from intCast_mem _ _) hx
  rw [frequency_apply,he,additive_integral 1 hi,additive_integral n hx,
    map_mul,map_intCast,Int.cast_one,mul_one,Complex.ofReal_mul,Complex.ofReal_intCast]
  simp only [mul_assoc]

theorem index_integer (q : ℚˣ) (z : ℍ) (n : ℤ) (hn : (q : ℚ) = n) :
    indexAt q z = fourier n (sectionAt z) := by
  rw [index_integral,hn]
  simp_rw [frequency_int]
  rfl

theorem index_positive (q : ℚˣ) (z : ℍ) (n : ℕ) (hn : (q : ℚ) = n) :
    indexAt q z = μ.real Set.univ •
      ((Real.sqrt z.im : ℂ) * ((∏ p ∈ n.primeFactors,
        (localTerm (primeRoots p) (n.factorization p) : ℂ)) *
        Function.Periodic.qParam 1 z ^ n)) := by
  rw [index_integer q z n (by simpa using hn)]
  apply fourier_all_positive
  exact Nat.pos_of_ne_zero (fun he => q.ne_zero (by rw [hn,he,Nat.cast_zero]))

theorem index_negative (q : ℚˣ) (z : ℍ) (n : ℤ) (hn : (q : ℚ) = n) (h : n < 0) :
    indexAt q z = 0 := by
  rw [index_integer q z n hn,sectionAt,fourier_explicit,Whittaker.c_of_nonpos h.le]
  simp

theorem index_nonintegral (q : ℚˣ) (z : ℍ) (hn : ∀ n : ℤ, (q : ℚ) ≠ n) :
    indexAt q z = 0 := by
  let b := πA (embedReal 1)
  have he (n : ℤ) : additive n b = 1 := by
    rw [show b = _ from rfl,additive_real,Complex.ofReal_one,mul_one,mul_comm (a := (2 * _ * _ : ℂ))]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have hx (a : CircleA) : along (sectionAt z) (a+b) = along (sectionAt z) a := by
    apply (expansion z (a+b)).unique
    simp_rw [additive_mul,he,mul_one]
    exact expansion z a
  have hq : frequency q b ≠ 1 := by
    intro h
    rw [frequency_scale,show b = _ from rfl,scaled_real,mul_one] at h
    obtain ⟨n,hk⟩ := arch_integer_of_additive (x := embedReal (q : ℚ)) (integers.zero_mem) h
    have H : archRing (embedReal (q : ℚ)) = ((q : ℚ) : ℝ) := by
      exact (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
        (NumberField.IsTotallyReal.isReal infinity)).apply_symm_apply _
    rw [H] at hk
    exact hn n (by exact_mod_cast hk)
  rw [index_integral]
  unfold μ
  have H := integral_add_right_eq_self (μ := (Measure.addHaar : Measure CircleA))
    (fun a => along (sectionAt z) a * conj (frequency q a)) b
  simp_rw [hx,frequency_scale,map_add,additive_mul,map_mul,← mul_assoc] at H
  rw [integral_mul_const] at H
  simp_rw [frequency_scale]
  by_contra ht
  apply hq
  rw [frequency_scale]
  apply star_injective
  rw [star_one]
  apply mul_left_cancel₀ ht
  rw [mul_one]
  exact H

end
end Level23.Adelic.Automorphic
