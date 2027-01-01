module
public import Level23.FamConstant
public import Level23.FamConstantWhittaker
public import Level23.AdelicOrthogonal

/-! The integer-frequency characters of the adelic circle, and the Fourier
expansion of the general lift on translates of the classical section. -/

@[expose] public section
open NumberField Topology Filter Matrix.GeneralLinearGroup UpperHalfPlane
open OMA.P_mo_398280_R1_H4
open MeasureTheory
open scoped Real ComplexConjugate
namespace Level23.Adelic.LevelN
noncomputable section

theorem upper_integral (N : ℕ) {x : F} (hx : x ∈ integers) : upper x ∈ K1 N := by
  have H (t : F) (ht : t ∈ integers) : cond N (upper t) := by
    refine ⟨?_,deep_zero N,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [upper,ht]
    · simpa [upper] using deep_zero N
  exact ⟨H x hx,H (-x) (integers.neg_mem hx)⟩

variable {N : ℕ} [NeZero N] (f : Form N)

theorem along_integral (z : ℍ) {x : A} (hx : x.2 ∈ integers) :
    along f (join (z.toSL2R : G ℝ) 1) (πA x) =
      Real.sqrt z.im * f (archRing x +ᵥ z) := by
  change lift f (upperRightHom x * join (z.toSL2R : G ℝ) 1) = _
  rw [lift_base, map_mul, arch_join, upper_arch, upper_translate, realValue_from_z, vadd_im]
  · rw [map_mul, finite_join, upper_finite, mul_one]
    exact upper_integral N hx
  · rw [map_mul, arch_join, upper_arch, upper_translate, Matrix.SpecialLinearGroup.coeToGL_det]
    simp

/-- Global Fourier series on the adelic circle for every point of the classical section. -/
theorem expansion (z : ℍ) (a : CircleA) :
    HasSum (fun n : ℤ ↦ coeff f n * Whittaker.W (|(n : ℝ)| * z.im) *
      Complex.exp (2 * π * Complex.I * n * z.re) * additive n a)
      (along f (join (z.toSL2R : G ℝ) 1) a) := by
  obtain ⟨x,hx,rfl⟩ := integral_representative a
  rw [along_integral f z hx]
  have H := sum_whittaker f (archRing x +ᵥ z)
  rw [vadd_im] at H
  refine H.congr_fun (fun n => ?_)
  rw [vadd_re,additive_integral n hx,Complex.ofReal_add,mul_add,
    Complex.exp_add]
  ring

/-- Fourier transform on the compact quotient. -/
def fourier (n : ℤ) (x : G A) : ℂ :=
  ∫ a, along f x a * conj (additive n a) ∂μ

theorem along_add (x : G A) (b : A) (a : CircleA) :
    along f (upperRightHom b * x) a = along f x (a + πA b) := by
  obtain ⟨y,_,rfl⟩ := integral_representative a
  rw [← map_add]
  change lift f (upperRightHom y * (upperRightHom b * x)) = lift f (upperRightHom (y + b) * x)
  rw [AddChar.map_add_eq_mul,mul_assoc]

theorem fourier_equivariant (n : ℤ) (x : G A) (b : A) :
    fourier f n (upperRightHom b * x) = additive n (πA b) * fourier f n x := by
  unfold fourier μ
  rw [← integral_add_right_eq_self (fun a =>
    along f x a * conj (additive n a)) (πA b), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  have he : additive n (πA b) * conj (additive n (πA b)) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_additive]
    norm_num
  rw [along_add,additive_mul,map_mul]
  linear_combination -(along f x (a + πA b) * conj (additive n a)) * he

theorem fourier_explicit (z : ℍ) (n : ℤ) :
    fourier f n (join (z.toSL2R : G ℝ) 1) = μ.real Set.univ •
      (coeff f n * Whittaker.W (|(n : ℝ)| * z.im) *
        Complex.exp (2 * Real.pi * Complex.I * n * z.re)) := by
  unfold fourier μ
  exact extract_coefficient additive additive_mul additive_real norm_additive additive_continuous
    Measure.addHaar (fun m => coeff f m * Whittaker.W (|(m : ℝ)| * z.im) *
      Complex.exp (2 * Real.pi * Complex.I * m * z.re)) _ (expansion f z) n

theorem fourier_nat (z : ℍ) (n : ℕ) :
    fourier f n (join (z.toSL2R : G ℝ) 1) = μ.real Set.univ •
      ((Real.sqrt z.im : ℂ) * ((qExpansion 1 f).coeff n * Function.Periodic.qParam 1 z ^ n)) := by
  rw [fourier_explicit,term_nat]

theorem fourier_one_ne_zero (h : (qExpansion 1 f).coeff 1 = 1) (z : ℍ) :
    fourier f 1 (join (z.toSL2R : G ℝ) 1) ≠ 0 := by
  have hm : μ.real Set.univ ≠ 0 := by
    unfold μ Measure.real
    exact ENNReal.toReal_ne_zero.mpr ⟨Measure.measure_univ_ne_zero.mpr (NeZero.ne _), measure_ne_top _ _⟩
  have hs : (Real.sqrt z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr z.im_pos).ne'
  have he := fourier_nat f z 1
  rw [Nat.cast_one,h,one_mul,pow_one] at he
  rw [he]
  exact smul_ne_zero hm (mul_ne_zero hs (Complex.exp_ne_zero _))

end
end Level23.Adelic.LevelN
