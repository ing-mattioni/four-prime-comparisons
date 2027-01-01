module
public import Level23.FamSystem
public import Level23.FamCuspVanishing

/-! Classical realization, with no restriction on the odd parameter or prime. -/
@[expose] public section
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
namespace Level23.Artin.CubicFamily
noncomputable section

variable {m : Parameter}

theorem System.cuspidal (h : System m) (γ : SL(2,ℤ)) :
    IsZeroAtImInfty (formFun m ∣[(1:ℤ)] γ) := by
  obtain ⟨_,he,hs⟩ := normalized_discr m
  exact Cusp.vanishes m he hs h.transformation h.bounded γ

def System.form (h : System m) : CuspForm (Gamma1 (level m)) 1 :=
  cuspForm (D := disc m) (m := m) h.transformation h.cuspidal

theorem System.nonzero (h : System m) : h.form ≠ 0 := by
  intro he
  exact theta_nonzero m (disc m) (congrArg (fun f : CuspForm (Gamma1 (level m)) 1 =>
    (f : ℍ → ℂ)) he)

structure Eigenform (m : Parameter) : Prop where
  cusp : ∀ γ : SL(2,ℤ), IsZeroAtImInfty (formFun m ∣[(1:ℤ)] γ)
  weight : Level23.Classical.WeightOne (nebentypus (disc m)) (formFun m)
  normalized : (qExpansion 1 (formFun m)).coeff 1 = 1
  coefficients : ∀ n : ℕ, (qExpansion 1 (formFun m)).coeff n = (fourier m (disc m) n : ℂ)
  eigen : ∀ p : ℕ, p.Prime → ∀ z : ℍ,
    nebentypus (disc m) p * formFun m (ofComplex (p * z)) +
      (∑ j ∈ Finset.range p, formFun m (ofComplex (((z : ℂ) + j) / p))) / p =
        fourier m (disc m) p * formFun m z

theorem System.eigenform (h : System m) : Eigenform m := by
  obtain ⟨_,he,_⟩ := normalized_discr m
  exact ⟨h.cuspidal,⟨⟨h.form,rfl⟩,Level23.Artin.CubicFamily.transformation he h.transformation⟩,
    theta_normalized m _,theta_qexpansion m _,eigen he⟩

end
end Level23.Artin.CubicFamily
