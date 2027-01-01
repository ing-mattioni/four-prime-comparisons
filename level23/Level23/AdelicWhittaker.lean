module
public import Level23.AdelicExpansion
public import Level23.AllPositive
public import Level23.AdelicOrthogonal

/-! The global Whittaker integrals of the adelic lift. -/
@[expose] public section
open MeasureTheory UpperHalfPlane Matrix.GeneralLinearGroup
open scoped ComplexConjugate
namespace Level23.Adelic
noncomputable section

/-- Fourier transform on the compact quotient. -/
def fourier (n : ℤ) (x : G A) : ℂ :=
  ∫ a, along x a * conj (additive n a) ∂μ

theorem along_add (x : G A) (b : A) (a : CircleA) :
    along (upperRightHom b * x) a = along x (a + πA b) := by
  obtain ⟨y,_,rfl⟩ := integral_representative a
  rw [← map_add]
  change lift (upperRightHom y * (upperRightHom b * x)) = lift (upperRightHom (y + b) * x)
  rw [AddChar.map_add_eq_mul,mul_assoc]

theorem fourier_equivariant (n : ℤ) (x : G A) (b : A) :
    fourier n (upperRightHom b * x) = additive n (πA b) * fourier n x := by
  unfold fourier μ
  rw [← integral_add_right_eq_self (fun a =>
    along x a * conj (additive n a)) (πA b), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  have he : additive n (πA b) * conj (additive n (πA b)) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_additive]
    norm_num
  rw [along_add,additive_mul,map_mul]
  linear_combination -(along x (a + πA b) * conj (additive n a)) * he

theorem fourier_explicit (z : ℍ) (n : ℤ) :
    fourier n (join (z.toSL2R : G ℝ) 1) = μ.real Set.univ •
      (Whittaker.c n * Whittaker.W (|(n : ℝ)| * z.im) *
        Complex.exp (2 * Real.pi * Complex.I * n * z.re)) := by
  unfold fourier μ
  exact extract_coefficient additive additive_mul additive_real norm_additive additive_continuous
    Measure.addHaar (fun m => Whittaker.c m * Whittaker.W (|(m : ℝ)| * z.im) *
      Complex.exp (2 * Real.pi * Complex.I * m * z.re)) _ (expansion z) n

theorem fourier_nat (z : ℍ) (n : ℕ) :
    fourier n (join (z.toSL2R : G ℝ) 1) = μ.real Set.univ •
      ((Real.sqrt z.im : ℂ) * ((e n : ℂ) * Function.Periodic.qParam 1 z ^ n)) := by
  rw [fourier_explicit,Whittaker.term_nat]

theorem fourier_all_positive (z : ℍ) (n : ℕ) (hn : 0 < n) :
    fourier n (join (z.toSL2R : G ℝ) 1) = μ.real Set.univ •
      ((Real.sqrt z.im : ℂ) * ((∏ p ∈ n.primeFactors,
        (localTerm (primeRoots p) (n.factorization p) : ℂ)) *
        Function.Periodic.qParam 1 z ^ n)) := by
  rw [fourier_nat,all_positive n hn,Int.cast_prod]

theorem fourier_one_ne_zero (z : ℍ) :
    fourier 1 (join (z.toSL2R : G ℝ) 1) ≠ 0 := by
  have hm : μ.real Set.univ ≠ 0 := by
    unfold μ Measure.real
    exact ENNReal.toReal_ne_zero.mpr ⟨Measure.measure_univ_ne_zero.mpr (NeZero.ne _), measure_ne_top _ _⟩
  have hs : (Real.sqrt z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr z.im_pos).ne'
  have he := fourier_nat z 1
  rw [Nat.cast_one,e_one,Int.cast_one,one_mul,pow_one] at he
  rw [he]
  exact smul_ne_zero hm (mul_ne_zero hs (Complex.exp_ne_zero _))

end
end Level23.Adelic
