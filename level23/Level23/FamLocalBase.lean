module
public import Level23.IdelicClass
public import Level23.IdealSieve
public import Level23.IndexEuler

/-!
For the odd cubic family, separate the only input from class field theory
(the Frobenius values of the class character) from the calculation of
the rational Euler factors. Class characters are extended by zero to the
zero ideal.
-/
@[expose] public section
open NumberField Ideal Polynomial
open scoped nonZeroDivisors Classical
namespace Level23.Artin.CubicFamily
noncomputable section

section
variable {K : Type} [Field K] [NumberField K]
    (c : ClassGroup (𝓞 K) →* ℂ)

def classValue (I : Ideal (𝓞 K)) : ℂ :=
  if h : I = 0 then 0 else c (ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_of_ne_zero h⟩)

theorem classValue_mk (I : (Ideal (𝓞 K))⁰) :
    classValue c I.val = c (ClassGroup.mk0 I) :=
  dite_eq_right (nonZeroDivisors.coe_ne_zero I)

theorem classValue_place (U : Idelic.Place K) :
    classValue c U.asIdeal = c (ClassGroup.mk0 (Idelic.prime K U)) :=
  classValue_mk c (Idelic.prime K U)

@[simp] theorem classValue_zero : classValue c 0 = 0 := dite_eq_left rfl

@[simp] theorem classValue_one : classValue c 1 = 1 := by
  exact (classValue_mk c 1).trans (by rw [map_one,map_one])

theorem classValue_mul (I J : Ideal (𝓞 K)) :
    classValue c (I * J) = classValue c I * classValue c J := by
  by_cases hi : I = 0
  · rw [hi, zero_mul, classValue_zero, zero_mul]
  by_cases hj : J = 0
  · rw [hj, mul_zero, classValue_zero, mul_zero]
  let X : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
  let Y : (Ideal (𝓞 K))⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero hj⟩
  change classValue c (X * Y).val = classValue c X.val * classValue c Y.val
  rw [classValue_mk, classValue_mk, classValue_mk, map_mul, map_mul]

theorem classValue_span {x : 𝓞 K} (hx : x ≠ 0) : classValue c (Ideal.span {x}) = 1 := by
  have hn : Ideal.span {x} ≠ 0 := by simpa using hx
  rw [classValue, dite_eq_right hn, (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero hn)).mpr (show (Ideal.span {x}).IsPrincipal from
    ⟨⟨x,rfl⟩⟩), map_one]

end

/-- Frobenius compatibility at every finite place of the quadratic field.
No choice of Frobenius in the absolute extension is made here. -/
def FrobValues (m : Parameter) (ψ : (E m).fixingSubgroup →* ℂ)
    (c : ClassGroup (𝓞 (E m)) →* ℂ) : Prop :=
  ∀ (U : Idelic.Place (E m)) (Q : Ideal (𝓞 (L m))), Q.IsMaximal → Q.LiesOver U.asIdeal →
    ∀ σ : Gal(L m/E m), IsArithFrobAt (𝓞 (E m)) σ Q →
      classValue c U.asIdeal = ψ ((E m).fixingSubgroupEquiv.symm σ)

end
end Level23.Artin.CubicFamily
