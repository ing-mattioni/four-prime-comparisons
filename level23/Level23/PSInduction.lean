module
public import Level23.PSRepresentation
public import Level23.PSConductor

/-! Normalized smooth induction for an arbitrary ordered pair of local characters. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSInd (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

abbrev LocalChar (v : Place) := (localRing v)ˣ →* ℂ

variable (α β : LocalChar v)

def multiplier (b : Mat v) : ℂ :=
  evalChar α (b 0 0) * evalChar β (b 1 1) *
    ((Real.sqrt ‖b 0 0‖ : ℂ) / (Real.sqrt ‖b 1 1‖ : ℂ))

def sections : Submodule ℂ (Mat v → ℂ) where
  carrier := {f | IsLocallyConstant f ∧ ∀ b : Mat v, b 1 0 = 0 →
    ∀ g, f (b*g) = multiplier α β b * f g}
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,k⟩
    exact ⟨hf.comp₂ hg (· + ·),fun b hb x => by simp [h b hb,k b hb,mul_add]⟩
  zero_mem' := ⟨IsLocallyConstant.const _,by simp⟩
  smul_mem' := by
    rintro c f ⟨hf,h⟩
    exact ⟨hf.comp (c * ·),fun b hb x => by simp [h b hb,mul_left_comm]⟩

theorem sections_trans {f : Mat v → ℂ} (h : f ∈ sections α β) (g : Mat v) :
    (fun x => f (x*g)) ∈ sections α β := by
  refine ⟨h.1.comp_continuous (continuous_id.mul (continuous_const (y := g))),?_⟩
  intro b hb x
  dsimp only
  rw [mul_assoc,h.2 b hb]


def rightTranslation (g : Mat v) : sections α β →ₗ[ℂ] sections α β where
  toFun f := ⟨fun x => f.val (x*g),sections_trans α β f.property g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def normalizedInduction : Representation ℂ (Mat v) (sections α β) where
  toFun := rightTranslation α β
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    exact congrArg f.val (mul_one g)
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact congrArg f.val (mul_assoc x g h).symm

theorem normalized_apply (g x : Mat v) (f : sections α β) :
    (normalizedInduction α β g f).val x = f.val (x*g) := rfl

def compactInner (f h : sections α β) : ℂ :=
  avgK v (fun k => conj (f.val k) * h.val k)

end
end Level23.Adelic.Principal
