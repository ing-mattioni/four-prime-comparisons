module
public import Level23.SplZetaLocal

/-! Generating functions for Dirichlet convolution at a prime and
the reciprocal of the degree-six splitting polynomial. -/
@[expose] public section
open NumberField PowerSeries
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section

def expansion (f : ArithmeticFunction ℂ) (p : ℕ) : PowerSeries ℂ :=
  mk (fun k : ℕ => f (p^k))

theorem expand_mul (p : ℕ) [hp : Fact p.Prime] (f g : ArithmeticFunction ℂ) :
    expansion (f * g) p = expansion f p * expansion g p := by
  apply PowerSeries.ext
  intro n
  rw [expansion,expansion,expansion,coeff_mk,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => f x * g y),Nat.sum_divisors_prime_pow hp.out,
    coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [coeff_mk,Nat.pow_div (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hp.out.pos]

theorem expand_geometric (p : ℕ) {f : ArithmeticFunction ℂ} {a : ℂ}
    (h : ∀ k : ℕ, f (p^k) = a^k) :
    expansion f p * (1 - C a * X) = 1 := by
  rw [mul_sub,mul_one,← mul_assoc]
  apply PowerSeries.ext
  intro n
  rw [map_sub,expansion,coeff_mk,h,coeff_one]
  cases n with
  | zero => simp
  | succ k => rw [coeff_succ_mul_X,coeff_mul_C,coeff_mk,h,pow_succ]; simp

variable (m : Parameter)

def constantSequence : ArithmeticFunction ℂ := toArithmeticFunction 1
def characterSequence := toArithmeticFunction (fun n : ℕ => nebentypus (disc m) n)
def planeSequence := toArithmeticFunction (fun n : ℕ => (fourier m (disc m) n : ℂ))

/-- The arithmetic function 1 ∗ χ ∗ a ∗ a, with Dirichlet convolution. -/
def coefficients := (constantSequence * characterSequence m) * (planeSequence m * planeSequence m)

theorem lifted_multiplicative (f : ℕ → ℂ) (hone : f 1 = 1)
    (h : ∀ a b, Nat.Coprime a b → f (a*b) = f a * f b) :
    (toArithmeticFunction f).IsMultiplicative := by
  refine ⟨hone,?_⟩
  intro a b hab
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simpa only [toArithmeticFunction,ArithmeticFunction.coe_mk,ha,hb,mul_ne_zero ha hb,
    ↓reduceIte] using h a b hab

theorem coefficients_multiplicative : (coefficients m).IsMultiplicative := by
  have hc : constantSequence.IsMultiplicative :=
    lifted_multiplicative 1 rfl (fun _ _ _ => (one_mul 1).symm)
  have hs : (characterSequence m).IsMultiplicative := by
    apply lifted_multiplicative
    · simp
    intro a b _
    rw [Nat.cast_mul,map_mul]
  have ha : (planeSequence m).IsMultiplicative := by
    apply lifted_multiplicative
    · rw [fourier_one,Int.cast_one]
    intro a b h
    rw [fourier_mul _ _ h,Int.cast_mul]
  exact (hc.mul hs).mul (ha.mul ha)

variable (p : ℕ) [hp : Fact p.Prime]

theorem expand_constant : expansion constantSequence p * (1 - X) = 1 := by
  rw [← one_mul (X : PowerSeries ℂ),← map_one (C (R := ℂ))]
  apply expand_geometric
  intro k
  simp [constantSequence,toArithmeticFunction,hp.out.ne_zero]

theorem expand_character :
    expansion (characterSequence m) p * (1 - C (nebentypus (disc m) p) * X) = 1 := by
  apply expand_geometric
  intro k
  simp [characterSequence,toArithmeticFunction,hp.out.ne_zero]

theorem expand_plane : expansion (planeSequence m) p *
    ((explicitEuler m (disc m) p).map (Int.castRingHom ℂ) : PowerSeries ℂ) = 1 := by
  simpa [expansion,planeSequence,toArithmeticFunction,hp.out.ne_zero] using
    local_inverse m (disc m) p

theorem expansion_inverse : expansion (coefficients m) p *
    (∏ I ∈ IdealSieve.above (L m) p, (1 - X ^ I.inertiaDeg ℤ : PowerSeries ℂ)) = 1 := by
  have hd := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) (splitting_complex_factor m p)
  rw [Polynomial.map_prod,map_prod] at hd
  simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X,Polynomial.coe_sub,Polynomial.coe_one,
    Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,Polynomial.coe_pow] at hd
  rw [hd,coefficients,expand_mul,expand_mul,expand_mul,pow_two,
    mul_mul_mul_comm (expansion constantSequence p * _),
    mul_mul_mul_comm (expansion constantSequence p),mul_mul_mul_comm (expansion (planeSequence m) p),
    expand_constant,expand_character,expand_plane,one_mul,one_mul]

end
end Level23.Artin.CubicFamily.Split
