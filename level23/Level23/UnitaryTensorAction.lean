module
public import Level23.UnitaryTensor
public import Level23.UnitaryGramTotal

/-! Componentwise translation of elementary tensors and the intertwining unitary. -/
@[expose] public section
open scoped Classical
namespace Level23.Adelic.Automorphic.Tensor
noncomputable section

def action : G A →* (Product ≃ₗᵢ[ℂ] Product) where
  toFun g := (equivalence.trans (petersson.π g)).trans equivalence.symm
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    change equivalence.symm (petersson.π (g*h) (equivalence x)) =
      equivalence.symm (petersson.π g (equivalence
        (equivalence.symm (petersson.π h (equivalence x)))))
    rw [equivalence.apply_symm_apply,petersson.mul_act]

theorem intertwines (g : G A) (x : Product) :
    equivalence (action g x) = petersson.π g (equivalence x) :=
  equivalence.apply_symm_apply _

theorem action_pure (g h : G A) : action g (pureVector h) = pureVector (g*h) := by
  apply equivalence.injective
  rw [intertwines]
  change petersson.π g (assemble (pureVector h)) = assemble (pureVector (g*h))
  rw [assemble_pure,assemble_pure,orbit,orbit,map_smul,petersson.mul_act]

theorem strong (v : Product) : Continuous (fun g => action g v) :=
  equivalence.symm.continuous.comp (petersson.strong (equivalence v))

theorem pure_inner (g h : G A) : inner ℂ (pureVector g) (pureVector h) = kernel g h := by
  rw [← assemble.inner_map_map,assemble_pure,assemble_pure,gram_formula]


theorem total (W : Submodule ℂ Product) (hc : IsClosed (W : Set Product))
    (hw : ∀ g, pureVector g ∈ W) : W = ⊤ :=
  productKernel.total W hc hw

theorem action_unique (g : G A) (T : Product →L[ℂ] Product)
    (ht : ∀ h, T (pureVector h) = pureVector (g*h)) :
    T = (action g).toContinuousLinearEquiv.toContinuousLinearMap :=
  productKernel.unique _ _ fun h => (ht h).trans (action_pure g h).symm

end
end Level23.Adelic.Automorphic.Tensor
