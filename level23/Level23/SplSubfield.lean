module
public import Level23.SplMatch

/-! Any number field admitting an embedding in the given normal
closure. Pullback on the geometric points is injective on H⁰ and
commutes with coefficient extension. -/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open ArtinMotive ArtinMotive.Geometry Representation
local notation "Qbar" => AlgebraicClosure ℚ
variable {m : Parameter} {B : Type} [Field B] [NumberField B] (j : B →ₐ[ℚ] L m)

def restrictPoint (x : Ω m) : GeometricPoint B :=
  pointsEquiv B (((pointsEquiv (L m)).symm x).comp j)

theorem restrictPoint_surj : Function.Surjective (restrictPoint j) := by
  intro y
  obtain ⟨z,rfl⟩ := (pointsEquiv B).surjective y
  let : Algebra B (L m) := j.toAlgebra
  let : IsScalarTower ℚ B (L m) := IsScalarTower.of_algebraMap_eq fun r => (j.commutes r).symm
  let : Algebra.IsAlgebraic B (L m) :=
    Algebra.IsAlgebraic.extendScalars (algebraMap ℚ B).injective
  obtain ⟨w,hw⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := ℚ) (L := B) (E := L m) (M := Qbar) z
  refine ⟨pointsEquiv (L m) w,?_⟩
  rw [restrictPoint,Equiv.symm_apply_apply]
  exact congrArg (pointsEquiv B) hw

theorem restrictPoint_action (g : Absolute) (x : Ω m) :
    restrictPoint j (gal m g x) = geometricAction B g (restrictPoint j x) := by
  obtain ⟨w,rfl⟩ := (pointsEquiv (L m)).surjective x
  simp only [restrictPoint,gal,pointsEquiv_action,Equiv.symm_apply_apply]
  rfl

variable {k K : Type} [Field k] [Field K]

abbrev SubfieldSpace (B k : Type) [Field B] [NumberField B] [Field k] :=
  Subrepresentation (hZero k (geometricAction B))

def pull (W : SubfieldSpace B k) : IntertwiningMap W.toRepresentation (H m k) where
  toLinearMap := { toFun := fun f => f.val ∘ restrictPoint j
                   map_add' := fun _ _ => rfl
                   map_smul' := fun _ _ => rfl }
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    funext y
    exact congrArg x.val (restrictPoint_action j g⁻¹ y).symm

theorem pull_injective (W : SubfieldSpace B k) : Function.Injective (pull j W) := by
  intro x y he
  apply Subtype.ext
  funext z
  obtain ⟨w,rfl⟩ := restrictPoint_surj j z
  exact congrFun he w

def pullEquiv (W : SubfieldSpace B k) :
    W.toRepresentation.Equiv (pull j W).range.toRepresentation :=
  rangeEquiv (pull j W) (pull_injective j W)

theorem pull_change (W : SubfieldSpace B k) (ι : k →+* K) :
    (pull j (changeCoeffs W ι)).range = changeCoeffs (pull j W).range ι := by
  apply Subrepresentation.toSubmodule_injective
  apply le_antisymm
  · rintro _ ⟨⟨x,hx⟩,rfl⟩
    change x ∘ restrictPoint j ∈ (changeCoeffs (pull j W).range ι).toSubmodule
    change x ∈ Submodule.span K (Set.range fun f : W.toSubmodule => ι ∘ f.val) at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f,rfl⟩ := hy
      exact Submodule.subset_span ⟨⟨_,f,rfl⟩,rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | smul a _ _ h => exact Submodule.smul_mem _ a h
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨_,f,rfl⟩,rfl⟩
    exact ⟨⟨ι ∘ f.val,Submodule.subset_span ⟨f,rfl⟩⟩,rfl⟩

end
end Level23.Artin.CubicFamily.Split
