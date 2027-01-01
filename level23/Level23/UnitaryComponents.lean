module
public import Level23.UnitaryRestriction
public import Level23.UnitaryElementary
public import Level23.PlaceTopology

/-!
The local factor representations and their componentwise tensor action.
-/
@[expose] public section
namespace Level23.Adelic.Automorphic.Tensor
open Form
noncomputable section

def realAction : G ℝ →* (Yreal ≃ₗᵢ[ℂ] Yreal) := petersson.restrictedRep realInc
def primeAction (v : Place) : G (localRing v) →* (Yp v ≃ₗᵢ[ℂ] Yp v) :=
  petersson.restrictedRep (embedP v)

theorem realAction_apply (g : G ℝ) (x : Yreal) :
    (realAction g x).val = petersson.π (realInc g) x.val := rfl

theorem primeAction_apply (v : Place) (g : G (localRing v)) (x : Yp v) :
    (primeAction v g x).val = petersson.π (embedP v g) x.val := rfl

theorem realAction_cont :
    Continuous (fun p : G ℝ × Yreal => realAction p.1 p.2) :=
  petersson.restrictedRep_cont realInc (join_cont.comp (continuous_id.prodMk continuous_const))

theorem primeAction_cont (v : Place) :
    Continuous (fun p : G (localRing v) × Yp v => primeAction v p.1 p.2) :=
  petersson.restrictedRep_cont (embedP v) (embedP_cont v)

theorem realAction_simple (W : Submodule ℂ Yreal) (hc : IsClosed (W : Set Yreal))
    (hw : ∀ g, ∀ x ∈ W, realAction g x ∈ W) : W = ⊥ ∨ W = ⊤ :=
  petersson.restrictedRep_simple realInc unique_type real_support W hc hw

theorem primeAction_simple (v : Place) (W : Submodule ℂ (Yp v)) (hc : IsClosed (W : Set (Yp v)))
    (hw : ∀ g, ∀ x ∈ W, primeAction v g x ∈ W) : W = ⊥ ∨ W = ⊤ :=
  petersson.restrictedRep_simple (embedP v) unique_type (place_support v) W hc hw

theorem realAction_vector (g h : G ℝ) :
    realAction g (realVector h) = realVector (g*h) := by
  apply Subtype.ext
  rw [realAction_apply]
  change petersson.π (realInc g) (orbit (realInc h)) = orbit (realInc (g*h))
  rw [orbit,orbit,map_smul,map_mul,petersson.mul_act]

theorem primeAction_vector (v : Place) (g h : G (localRing v)) :
    primeAction v g (primeVector v h) = primeVector v (g*h) := by
  apply Subtype.ext
  rw [primeAction_apply]
  change petersson.π (embedP v g) (orbit (embedP v h)) = orbit (embedP v (g*h))
  rw [orbit,orbit,map_smul,map_mul,petersson.mul_act]

theorem real_total (W : Submodule ℂ Yreal) (hc : IsClosed (W : Set Yreal))
    (hw : ∀ g, realVector g ∈ W) : W = ⊤ := by
  apply petersson.local_total realInc W hc
  intro g
  have he : scalar⁻¹ • realVector g = (⟨petersson.π (realInc g) petersson.vector,
      petersson.local_contains _ _ ⟨g,rfl⟩⟩ : Yreal) := by
    apply Subtype.ext
    change scalar⁻¹ • orbit (realInc g) = _
    rw [orbit,smul_smul,inv_mul_cancel₀ scalar_ne_zero,one_smul]
  rw [← he]
  exact W.smul_mem _ (hw g)

theorem prime_total (v : Place) (W : Submodule ℂ (Yp v)) (hc : IsClosed (W : Set (Yp v)))
    (hw : ∀ g, primeVector v g ∈ W) : W = ⊤ := by
  apply petersson.local_total (embedP v) W hc
  intro g
  have he : scalar⁻¹ • primeVector v g = (⟨petersson.π (embedP v g) petersson.vector,
      petersson.local_contains _ _ ⟨g,rfl⟩⟩ : Yp v) := by
    apply Subtype.ext
    change scalar⁻¹ • orbit (embedP v g) = _
    rw [orbit,smul_smul,inv_mul_cancel₀ scalar_ne_zero,one_smul]
  rw [← he]
  exact W.smul_mem _ (hw g)

theorem componentwise (g h : G A) :
    action g (pureVector h) = pureVector (g*h) ∧
    realVector (arch (g*h)) = realAction (arch g) (realVector (arch h)) ∧
    ∀ v, primeVector v (atP v (finitePart (g*h))) =
      primeAction v (atP v (finitePart g)) (primeVector v (atP v (finitePart h))) := by
  refine ⟨action_pure _ _,?_,?_⟩
  · rw [realAction_vector,map_mul]
  · intro v
    rw [primeAction_vector,map_mul,map_mul]

end
end Level23.Adelic.Automorphic.Tensor
