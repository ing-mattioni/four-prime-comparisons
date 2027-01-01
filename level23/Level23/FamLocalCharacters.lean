module
public import Level23.FamLocalBase

/-! Quadratic products of the two inducing values in the standard representation. -/
@[expose] public section
open NumberField Ideal Polynomial
open scoped Classical
namespace Level23.Artin.CubicFamily
noncomputable section
open CubicInduction

variable (m : Parameter) {ψ : (E m).fixingSubgroup →* ℂ}

theorem order_three_primitive (hψ : orderOf ψ = 3)
    {g : (E m).fixingSubgroup} (hg : g ≠ 1) : ψ g ≠ 1 := by
  intro he
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hc := (IsGalois.card_fixingSubgroup_eq_finrank (E m)).trans (cubic m)
  have ht : ψ = 1 := by
    ext x
    obtain ⟨n,rfl⟩ := mem_powers_of_prime_card (g' := x) hc hg
    rw [map_pow, he, one_pow, MonoidHom.one_apply]
  rw [ht, orderOf_one] at hψ
  contradiction

theorem order_three_val (hψ : orderOf ψ = 3)
    (g : (E m).fixingSubgroup) : ψ g ^ 3 = 1 := by
  rw [← hψ, ← MonoidHom.pow_apply, pow_orderOf_eq_one, MonoidHom.one_apply]

theorem split_trace (hψ : orderOf ψ = 3) (g : (E m).fixingSubgroup)
    (v : ℂ) (hv : ψ g * v = 1) :
    ((std (action m g.val)).trace : ℂ) = ψ g + v ∧ (std (action m g.val)).det = 1 := by
  have h := (mem_E m g.val).mp g.property
  have hd : (std (action m g.val)).det = 1 := by
    rcases h with t|t|t <;> rw [t] <;> decide +kernel
  refine ⟨?_,hd⟩
  by_cases hg : g = 1
  · rw [hg,map_one,one_mul] at hv
    rw [hg,hv,map_one,Subgroup.coe_one,map_one,show (std 1).trace = 2 by decide +kernel]
    norm_num
  have hs : (std (action m g.val)).trace = -1 := by
    rcases h with t|t|t
    · exact (hg (Subtype.ext (action_injective m (t.trans (map_one _).symm)))).elim
    · rw [t]; decide +kernel
    · rw [t]; decide +kernel
  have hq : ψ g ^ 2 + ψ g + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (order_three_primitive m hψ hg))
    linear_combination order_three_val m hψ g
  have hn : ψ g ≠ 0 := fun hzero => zero_ne_one (α := ℂ) (by rwa [hzero,zero_mul] at hv)
  rw [hs]
  push_cast
  apply mul_left_cancel₀ hn
  linear_combination -hq - hv

def fullPolynomial (s : S) : ℤ[X] :=
  1 - C (std s).trace * X + C (std s).det * X^2

theorem split_polynomial (hψ : orderOf ψ = 3) (g : (E m).fixingSubgroup)
    (v : ℂ) (hv : ψ g * v = 1) :
    (1 - C (ψ g) * X) * (1 - C v * X) =
    (fullPolynomial (action m g.val)).map (Int.castRingHom ℂ) := by
  obtain ⟨ht,hd⟩ := split_trace m hψ g v hv
  have ht' : Int.castRingHom ℂ (std (action m g.val)).trace = ψ g + v := ht
  simp only [fullPolynomial,hd,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_one,Polynomial.map_pow,map_X,map_C,ht',map_add,map_one]
  have hv' : C (ψ g) * C v = (1 : ℂ[X]) := by rw [← map_mul,hv,map_one]
  linear_combination X^2 * hv'

theorem inert_polynomial {g : Gal(L m/ℚ)} (hg : g ∉ (E m).fixingSubgroup) :
    (1 - X^2 : ℂ[X]) = (fullPolynomial (action m g)).map (Int.castRingHom ℂ) := by
  rw [mem_E] at hg
  have aux : ∀ s : S, ¬ (s = 1 ∨ s = rot ∨ s = rot * rot) →
      (std s).trace = 0 ∧ (std s).det = -1 := by decide +kernel
  obtain ⟨ht,hd⟩ := aux (action m g) hg
  simp [fullPolynomial,ht,hd,sub_eq_add_neg]

end
end Level23.Artin.CubicFamily
