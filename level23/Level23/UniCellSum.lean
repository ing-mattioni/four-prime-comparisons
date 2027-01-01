module
public import Level23.UniCellLevel

/-! The local level and the normalized double coset representatives,
including a squarefree conductor with any number of ramified places. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic.Uniform
noncomputable section

local instance instPrimeCellSum (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable (v : Place) [Spec v]

theorem split_sum (f : Ixp v → ℂ) (a b : ℂ)
    (hu : ∀ i, f ⟨some i,Or.inr rfl⟩ = a)
    (hd : ∀ h, f ⟨none,h⟩ = b) :
    ∑ i, f i = (prime v : ℂ) * a + (if bad v then 0 else b) := by
  by_cases hv : bad v
  · let e : Fin (prime v) ≃ Ixp v := Equiv.ofBijective
      (fun i ↦ ⟨some i, Or.inr rfl⟩) (by
        constructor
        · intro i j he
          exact Option.some.inj (congrArg Subtype.val he)
        · rintro ⟨i, hi⟩
          cases i with
          | none => simp [hv] at hi
          | some i => exact ⟨i,rfl⟩)
    rw [← Equiv.sum_comp e f,ite_eq_left hv,add_zero]
    have he (i) : f (e i) = a := hu _
    simp [he]
  · let e : Option (Fin (prime v)) ≃ Ixp v :=
      { toFun := fun i ↦ ⟨i, Or.inl hv⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Equiv.sum_comp e f, Fintype.sum_option,ite_eq_right hv]
    have he (i) : f (e (some i)) = a := hu _
    have hf : f (e none) = b := hd _
    simp [he,hf,add_comm]

end
end Level23.Adelic.Uniform
