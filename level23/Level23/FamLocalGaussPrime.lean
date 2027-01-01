module
public import Level23.FamLocalScale

/-!
For a prime dividing the squarefree discriminant the binary form has
rank one. Summation over the free coordinate reduces its multiplier
to that of the one-dimensional quadratic Gauss sum.
-/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily.Binary
noncomputable section

section Field
variable {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) (hψ : Function.Injective ψ)

include hψ in
private theorem linear_sum {A : F} (hA : A ≠ 0) : ∑ x, ψ (A*x) = 0 := by
  have hn : ψ ≠ 0 := by
    intro hz
    exact one_ne_zero (α := F) (hψ (by rw [hz]; rfl))
  exact (Fintype.sum_equiv (Equiv.mulLeft₀ A hA) _ ψ fun _ => rfl).trans
    (AddChar.sum_eq_zero_iff_ne_zero.mpr hn)

include hψ in
theorem square_sum [DecidableEq F] (hF : ringChar F ≠ 2) {A : F} (hA : A ≠ 0) :
    ∑ x, ψ (A*x^2) = ∑ x, (quadraticChar F x : ℂ)*ψ (A*x) := by
  calc
    _ = ∑ y : F, ∑ x ∈ Finset.univ.filter (fun x : F => x^2 = y), ψ (A*x^2) :=
      (Finset.sum_fiberwise _ (fun x : F => x^2) _).symm
    _ = ∑ y : F, ((quadraticChar F y : ℂ)+1)*ψ (A*y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      let s := Finset.univ.filter (fun x : F => x^2 = y)
      have hh : (s.card : ℂ) = (quadraticChar F y : ℂ)+1 := by
        have h := quadraticChar_card_sqrts hF y
        rw [Set.toFinset_ofPred] at h
        exact_mod_cast h
      rw [← hh]
      calc
        _ = ∑ _x ∈ s, ψ (A*y) := Finset.sum_congr rfl (fun x hx => by
          rw [(Finset.mem_filter.mp hx).2])
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
    _ = _ := by simp only [add_mul,one_mul,Finset.sum_add_distrib,linear_sum ψ hψ hA,add_zero]

include hψ in
theorem square_sum_ratio [DecidableEq F] (hF : ringChar F ≠ 2) {A a : F} (hA : A ≠ 0) (ha : a ≠ 0) :
    ∑ x, ψ (a*(A*x^2)) = (quadraticChar F a : ℂ)*∑ x, ψ (A*x^2) := by
  simp only [← mul_assoc a]
  rw [square_sum ψ hψ hF (mul_ne_zero ha hA),square_sum ψ hψ hF hA,Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft₀ a ha)
  intro x
  have hχ : (quadraticChar F a : ℂ)^2 = 1 := by exact_mod_cast quadraticChar_sq_one ha
  change _ = _ * (↑(quadraticChar F (a*x))*ψ (A*(a*x)))
  rw [map_mul (quadraticChar F),Int.cast_mul,show a*A*x = A*(a*x) by ring]
  linear_combination -(quadraticChar F x : ℂ)*ψ (A*(a*x))*hχ

theorem rank_one_sum (A B C a : F) (hF : ringChar F ≠ 2)
    (hA : A ≠ 0) (h : 4*A*C-B^2=0) :
    sum A B C a ψ = (Fintype.card F : ℂ) * ∑ x, ψ (a*(A*x^2)) := by
  have h2 : (2 : F) ≠ 0 := by
    exact Ring.two_ne_zero hF
  let t := B / (2*A)
  have he (x y : F) : form A B C (x,y) = A*(x+t*y)^2 := by
    simp only [form,t]
    field_simp
    linear_combination y^2*h
  rw [sum,Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _ = ∑ _y : F, ∑ x, ψ (a*(A*x^2)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      exact Fintype.sum_equiv (Equiv.addRight (t*y)) _ _ (fun x => by
        rw [he]; rfl)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem sum_swap (A B C a : F) : sum A B C a ψ = sum C B A a ψ := by
  apply Fintype.sum_equiv (Equiv.prodComm _ _)
  intro z
  simp only [form,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap]
  congr 2
  ring

include hψ in
theorem rank_one_ratio [DecidableEq F] (A B C a : F) (hF : ringChar F ≠ 2)
    (hAC : A ≠ 0 ∨ C ≠ 0) (h : 4*A*C-B^2=0) (ha : a ≠ 0) :
    sum A B C a ψ = (quadraticChar F a : ℂ) * sum A B C 1 ψ := by
  have aux (X Y : F) (hx : X ≠ 0) (hd : 4*X*Y-B^2=0) :
      sum X B Y a ψ = (quadraticChar F a : ℂ) * sum X B Y 1 ψ := by
    rw [rank_one_sum ψ X B Y a hF hx hd,rank_one_sum ψ X B Y 1 hF hx hd,
      square_sum_ratio ψ hψ hF hx ha]
    simp only [one_mul,mul_left_comm]
  rcases hAC with hA|hC
  · exact aux A C hA h
  · rw [sum_swap ψ A B C a,sum_swap ψ A B C 1]
    exact aux C A hC (by linear_combination h)

end Field
end
end Level23.Artin.CubicFamily.Binary
