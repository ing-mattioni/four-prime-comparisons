module
public import Level23.UnitaryFull
public import Level23.UnitaryGramLift

/-!
The restricted tensor representation acts componentwise on every pure
tensor. The canonical isometry intertwines this action with the Petersson action.
-/
@[expose] public section
namespace Level23.Adelic.Automorphic.Tensor
noncomputable section

def move (g : G A) (x : Tuple) : Tuple :=
  (realAction (arch g) x.1,
    ⟨fun v => primeAction v (atP v (finitePart g)) (x.2.val v),by
      filter_upwards [x.2.property,restricted g] with v hv h
      rw [hv,base,primeAction_vector,mul_one,h]⟩)

theorem move_inner (g : G A) (x y : Tuple) :
    fullKernel.K (move g x) (move g y) = fullKernel.K x y := by
  change Restricted.k (move g x) (move g y) = Restricted.k x y
  simp only [Restricted.k,move,LinearIsometryEquiv.inner_map_map]

theorem move_translated (g h : G A) : move g (translated h) = translated (g*h) :=
  Prod.ext (componentwise g h).2.1.symm
    (Subtype.ext (funext fun v => ((componentwise g h).2.2 v).symm))

def moveIso (g : G A) : Full →ₗᵢ[ℂ] Full :=
  fullKernel.lift (move g) (move_inner g)

theorem moveIso_pure (g : G A) (x : Tuple) : moveIso g (pure x) = pure (move g x) :=
  fullKernel.lift_apply (move g) (move_inner g) x

theorem intertwines_full (g : G A) (x : Full) :
    decomposition (moveIso g x) = petersson.π g (decomposition x) := by
  let T := (decomposition.toLinearIsometry.comp (moveIso g)).comp extend
  let S := ((petersson.π g).toLinearIsometry.comp decomposition.toLinearIsometry).comp extend
  have he : T = S := by
    refine productKernel.lift_unique T S fun h => ?_
    change decomposition (moveIso g (extend (pureVector h))) =
      petersson.π g (decomposition (extend (pureVector h)))
    rw [extend_pure,moveIso_pure,move_translated,decomposition_translated,
      decomposition_translated,orbit,orbit,map_smul,petersson.mul_act]
  obtain ⟨y,rfl⟩ := extend_onto x
  exact DFunLike.congr_fun he y

theorem decomposition_pure (g : G A) (x : Tuple) :
    decomposition (pure (move g x)) = petersson.π g (decomposition (pure x)) := by
  rw [← moveIso_pure,intertwines_full]

def fullAction : G A →* (Full ≃ₗᵢ[ℂ] Full) where
  toFun g := (decomposition.trans (petersson.π g)).trans decomposition.symm
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    change decomposition.symm (petersson.π (g*h) (decomposition x)) =
      decomposition.symm (petersson.π g (decomposition
        (decomposition.symm (petersson.π h (decomposition x)))))
    rw [decomposition.apply_symm_apply,petersson.mul_act]

theorem full_intertwining (g : G A) (x : Full) :
    decomposition (fullAction g x) = petersson.π g (decomposition x) :=
  decomposition.apply_symm_apply _

theorem fullAction_pure (g : G A) (x : Tuple) :
    fullAction g (pure x) = pure (move g x) := by
  apply decomposition.injective
  rw [full_intertwining,decomposition_pure]

theorem fullAction_cont : Continuous (fun p : G A × Full => fullAction p.1 p.2) := by
  apply decomposition.isometry.isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def,full_intertwining]
  have h := petersson.joint.comp
    (continuous_fst.prodMk (decomposition.continuous.comp continuous_snd) :
      Continuous (fun p : G A × Full => (p.1,decomposition p.2)))
  exact h

end
end Level23.Adelic.Automorphic.Tensor
