module
public import Level23.PSGlobal

/-! The global action is componentwise, strongly continuous, and uniquely normalized. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.Adelic.Principal.Global
open Automorphic
noncomputable section

local instance instPrimePSGlobalAction (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable (P : ∀ v, Param v)


def move (g : G A) (x : Tuple P) : Tuple P :=
  (Tensor.realAction (arch g) x.1,
    ⟨fun v => (P v).π (atP v (finitePart g)) (x.2.val v),by
      filter_upwards [x.2.property,Tensor.restricted g] with v hv h
      apply (P v).intertwiner.injective
      rw [hv,base,Param.intertwines,Param.intertwiner_unit,Tensor.primeAction_vector,mul_one,h]⟩)

theorem identify_move (g : G A) (x : Tuple P) :
    identify P (move P g x) = Tensor.move g (identify P x) :=
  Prod.ext rfl (Subtype.ext (funext fun v => (P v).intertwines _ _))

theorem move_inner (g : G A) (x y : Tuple P) :
    inner ℂ (pure P (move P g x)) (pure P (move P g y)) = inner ℂ (pure P x) (pure P y) := by
  simp only [pure_inner,move,LinearIsometryEquiv.inner_map_map]

theorem assemble_move (g : G A) (x : Tuple P) :
    assemble P (pure P (move P g x)) = petersson.π g (assemble P (pure P x)) := by
  rw [assemble_pure,identify_move,Tensor.decomposition_pure,assemble_pure]

def action : G A →* (Full P ≃ₗᵢ[ℂ] Full P) where
  toFun g := ((assemble P).trans (petersson.π g)).trans (assemble P).symm
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    change (assemble P).symm (petersson.π (g*h) (assemble P x)) =
      (assemble P).symm (petersson.π g (assemble P
        ((assemble P).symm (petersson.π h (assemble P x)))))
    rw [LinearIsometryEquiv.apply_symm_apply,petersson.mul_act]

theorem intertwines (g : G A) (x : Full P) :
    assemble P (action P g x) = petersson.π g (assemble P x) :=
  (assemble P).apply_symm_apply _

theorem act_pure (g : G A) (x : Tuple P) :
    action P g (pure P x) = pure P (move P g x) := by
  apply (assemble P).injective
  rw [intertwines,assemble_move]

theorem action_cont : Continuous (fun p : G A × Full P => action P p.1 p.2) := by
  apply (assemble P).isometry.isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def,intertwines]
  have h := petersson.joint.comp (continuous_fst.prodMk ((assemble P).continuous.comp continuous_snd) :
    Continuous (fun p : G A × Full P => (p.1,assemble P p.2)))
  exact h

theorem unitary_action (g : G A) (x : Full P) :
    unitary P (action P g x) = Tensor.fullAction g (unitary P x) := by
  apply Tensor.decomposition.injective
  rw [Tensor.full_intertwining]
  exact intertwines P g x

theorem assemble_unique (T : Full P ≃ₗᵢ[ℂ] petersson.H)
    (ht : ∀ (g : G A) (x : Full P), T (action P g x) = petersson.π g (T x))
    (h0 : T (pure P (reference P)) = Tensor.scalar • petersson.vector) :
    T = assemble P := by
  have he : (unitary P).symm.trans T = Tensor.decomposition := by
    refine Tensor.decomposition_unique _ ?_ ?_
    · intro g x
      obtain ⟨y,rfl⟩ := (unitary P).surjective x
      change T ((unitary P).symm (Tensor.fullAction g (unitary P y))) =
        petersson.π g (T ((unitary P).symm (unitary P y)))
      rw [← unitary_action,LinearIsometryEquiv.symm_apply_apply,
        LinearIsometryEquiv.symm_apply_apply,ht]
    · change T ((unitary P).symm (Tensor.pure Tensor.reference)) = _
      rw [← identify_reference P,← unitary_pure,LinearIsometryEquiv.symm_apply_apply,h0]
  ext x
  change T x = Tensor.decomposition (unitary P x)
  rw [← he,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]

theorem assemble_real (x : Tensor.Yreal) :
    assemble P (pure P (x,(reference P).2)) = x.val := by
  have he : identify P (x,(reference P).2) = (x,Tensor.reference.2) :=
    Prod.ext rfl (Subtype.ext (funext fun v => (P v).intertwiner_unit))
  rw [assemble_pure,he,Tensor.decomposition_real]

theorem assemble_prime (v : Place) (x : (P v).H) :
    assemble P (pure P (Restricted.replace (reference P) v x)) =
      ((P v).intertwiner x).val := by
  have he : identify P (Restricted.replace (reference P) v x) =
      Restricted.replace Tensor.reference v ((P v).intertwiner x) := by
    refine Prod.ext rfl (Subtype.ext (funext fun w => ?_))
    change (P w).intertwiner (Function.update (base P) v x w) =
      Function.update Tensor.base v ((P v).intertwiner x) w
    by_cases hw : w = v
    · subst w
      rw [Function.update_self,Function.update_self]
    rw [Function.update_of_ne hw,Function.update_of_ne hw,base,
      Param.intertwiner_unit,Tensor.base]
  rw [assemble_pure,he,Tensor.decomposition_prime]

end
end Level23.Adelic.Principal.Global
