module
public import Level23.FamConstantExpansion
public import Level23.WhittakerValues

/-!
Faithfulness of the adelic Whittaker function at all levels.
The test for equality works even for lifts with different levels.
-/
@[expose] public section
open MeasureTheory UpperHalfPlane Matrix.GeneralLinearGroup
open scoped ComplexConjugate
namespace Level23.Adelic.LevelN
noncomputable section

open Level23.Adelic.Automorphic
variable {N : ℕ} [NeZero N] (f : Form N)

theorem index_integral (q : ℚˣ) (x : G A) :
    fourier f 1 (diagonal (scale q 1) * x) =
      ∫ a, along f x a * conj (frequency q a) ∂μ := by
  simp_rw [frequency_scale]
  unfold fourier
  conv_lhs =>
    rw [← (preserves_circle (scaleA q)).integral_comp (scaleA q).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with a
  obtain ⟨y,_,rfl⟩ := integral_representative a
  rw [scale_apply]
  congr 1
  change lift f (upperRightHom (inj (q:ℚ) * y) * (diagonal (scale q 1) * x)) =
    lift f (upperRightHom y * x)
  rw [← mul_assoc,scaled_upper,mul_assoc,left]

private theorem integrable_frequency (x : G A) (q : ℚ) :
    Integrable (fun a => along f x a * conj (frequency q a)) μ := by
  unfold μ
  have hc : Continuous (fun a => along f x a * conj (frequency q a)) :=
    (along_cont f x).mul (continuous_star.comp (frequency_cont q))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The single Whittaker function of the lifted vector determines the lift everywhere. -/
theorem faithful {M : ℕ} [NeZero M] (g : Form M) (h : fourier f 1 = fourier g 1) :
    lift f = lift g := by
  funext x
  have he : along f x - along g x = 0 := by
    apply separating_fourier frequency frequency_cont frequency_zero frequency_mul
      frequency_conj frequency_separates _ ((along_cont f x).sub (along_cont g x))
    intro q
    simp only [Pi.sub_apply,sub_mul]
    rw [integral_sub (integrable_frequency f x q) (integrable_frequency g x q),sub_eq_zero]
    by_cases hq : q = 0
    · subst q
      simp_rw [frequency_zero,map_one,mul_one,cuspidal]
    let r := Units.mk0 q hq
    have H := congrFun h (diagonal (scale r 1) * x)
    rw [index_integral,index_integral] at H
    exact H
  have hx := congrFun (sub_eq_zero.mp he) (πA 0)
  change lift f (upperRightHom (0:A) * x) = lift g (upperRightHom (0:A) * x) at hx
  simpa using hx

theorem fourier_injective (N : ℕ) [NeZero N] :
    Function.Injective (fun f : Form N => fourier f 1) := by
  intro f g h
  exact injective N (faithful f g h)

theorem index_integer (q : ℚˣ) (x : G A) (n : ℤ) (hn : (q : ℚ) = n) :
    fourier f 1 (diagonal (scale q 1) * x) = fourier f n x := by
  rw [index_integral,hn]
  simp_rw [frequency_int]
  rfl

theorem index_positive (q : ℚˣ) (z : ℍ) (n : ℕ) (hn : (q : ℚ) = n) :
    fourier f 1 (diagonal (scale q 1) * sectionAt z) = μ.real Set.univ •
      ((Real.sqrt z.im : ℂ) * ((qExpansion 1 f).coeff n * Function.Periodic.qParam 1 z ^ n)) := by
  rw [index_integer f q _ n (by simpa using hn)]
  exact fourier_nat f z n

theorem index_negative (q : ℚˣ) (z : ℍ) (n : ℤ) (hn : (q : ℚ) = n) (h : n < 0) :
    fourier f 1 (diagonal (scale q 1) * sectionAt z) = 0 := by
  rw [index_integer f q _ n hn,sectionAt,fourier_explicit,coeff_nonpos _ h.le]
  simp

theorem index_nonintegral (q : ℚˣ) (z : ℍ) (hn : ∀ n : ℤ, (q : ℚ) ≠ n) :
    fourier f 1 (diagonal (scale q 1) * sectionAt z) = 0 := by
  let b := πA (embedReal 1)
  have he (n : ℤ) : additive n b = 1 := by
    rw [show b = _ from rfl,additive_real,Complex.ofReal_one,mul_one,mul_comm (a := (2 * _ * _ : ℂ))]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have hx (a : CircleA) : along f (sectionAt z) (a+b) = along f (sectionAt z) a := by
    apply (expansion f z (a+b)).unique
    simp_rw [additive_mul,he,mul_one]
    exact expansion f z a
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
    (fun a => along f (sectionAt z) a * conj (frequency q a)) b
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
end Level23.Adelic.LevelN
