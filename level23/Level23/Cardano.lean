module
public import Level23.Trace

/-! A cube test in the quadratic algebra K[s]/(s²+3), written in coordinates.
It works whether or not the algebra is a field. -/
@[expose] public section
namespace Level23
variable {K : Type*} [Field K]

/-- The element a + b s is a cube, where s² = -3. -/
def PairCube (a b : K) : Prop :=
  ∃ u v : K, u^3-9*u*v^2 = a ∧ 3*u^2*v-3*v^3 = b

theorem cardano {d : K} (hd : d^2 = -23) (hne : d ≠ 0) (h6 : (6:K) ≠ 0) :
    (∃ x : K, x^3-x-1=0) ↔ PairCube 108 (12*d) := by
  constructor
  · rintro ⟨x,hx⟩
    have ha : (4-3*x^2)*(3*x^2-1)^2 = d^2 := by
      linear_combination -(27*x^3-27*x+27)*hx - hd
    have ht : 3*x^2-1 ≠ 0 := by
      intro he
      simp [he] at ha
      exact pow_ne_zero 2 hne ha.symm
    let w := d/(3*x^2-1)
    have hw : w^2 = 4-3*x^2 := by
      unfold w
      rw [div_pow, div_eq_iff (pow_ne_zero 2 ht)]
      exact ha.symm
    have hw' : w*(3*x^2-1) = d := div_mul_cancel₀ _ ht
    refine ⟨3*x,w,?_,?_⟩
    · linear_combination 108*hx - 27*x*hw
    · linear_combination 12*hw' - 3*w*hw
  · rintro ⟨u,v,hu,hv⟩
    let n := u^2+3*v^2
    have hn : n^3=12^3 := by
      unfold n
      linear_combination (u^3-9*u*v^2+108)*hu + 3*(3*u^2*v-3*v^3+12*d)*hv + 432*hd
    have h3 : (3:K) ≠ 0 := by
      intro he
      exact h6 (by linear_combination 2*he)
    by_cases hn' : n=12
    · refine ⟨u/3,?_⟩
      unfold n at hn'
      apply mul_left_cancel₀ (pow_ne_zero 3 h6)
      have hh : (6:K)^3*((u/3)^3-u/3-1) = 8*u^3-72*u-216 := by field_simp; ring
      rw [hh, mul_zero]
      linear_combination 2*hu + 6*u*hn'
    have hq : n^2+12*n+144=0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hn')
      linear_combination hn
    let r := (n+6)/6
    have hr : r^2 = -3 := by
      unfold r
      rw [div_pow, div_eq_iff (pow_ne_zero 2 h6)]
      linear_combination hq
    let z := u+r*v
    have hz : z^3=108+12*r*d := by
      unfold z
      linear_combination hu + r*hv + (3*u*v^2+r*v^3)*hr
    have he : z^6-216*z^3+1728=0 := by
      linear_combination (z^3-108+12*r*d)*hz + 144*d^2*hr - 432*hd
    have hz0 : z ≠ 0 := by
      intro hz0
      have h2 : (2:K) ≠ 0 := by
        intro he'
        exact h6 (by linear_combination 3*he')
      have h12 : (12:K) ≠ 0 := by
        rw [show (12:K)=2*6 by ring]
        exact mul_ne_zero h2 h6
      apply pow_ne_zero 3 h12
      rw [hz0] at he
      linear_combination he
    refine ⟨(z^2+12)/(6*z),?_⟩
    have h6z := mul_ne_zero h6 hz0
    apply mul_left_cancel₀ (pow_ne_zero 3 h6z)
    rw [mul_zero]
    calc
      _ = z^6-216*z^3+1728 := by field_simp; ring
      _ = 0 := he

end Level23
