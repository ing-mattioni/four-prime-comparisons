module
public import Level23.PSHilbert
public import Level23.PSMeasureInvariant

/-! Right translation is unitary for the normalized parabolic induction. -/
@[expose] public section
open NumberField IsDedekindDomain UniformSpace
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSAct (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

namespace Param
variable (P : Param v)

theorem invariant (f h : P.smooth) (g : Mat v) :
    P.pair (P.translate g f) (P.translate g h) = P.pair f h :=
  avg_invariant v (fun k => conj (f.val k) * h.val k)
    (f.property.1.continuous.star.mul h.property.1.continuous) (P.pair_density f h) g

def preAct (g : Mat v) : P.Pre →ₗᵢ[ℂ] P.Pre where
  toLinearMap := P.idPre.toLinearMap.comp ((P.translate g).comp P.idPre.symm.toLinearMap)
  norm_map' f := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) f]
    exact congrArg (fun z : ℂ => Real.sqrt z.re)
      (P.invariant (P.idPre.symm f) (P.idPre.symm f) g)

def U (g : Mat v) : P.H →ₗᵢ[ℂ] P.H := (P.preAct g).completion

theorem U_embed (g : Mat v) (f : P.smooth) :
    P.U g (P.embed f) = P.embed (P.translate g f) :=
  (P.preAct g).completion_apply_coe (P.idPre f)

theorem U_one (x : P.H) : P.U 1 x = x := by
  refine P.dense.induction_on x (isClosed_eq (P.U 1).continuous continuous_id) ?_
  intro f
  simp [U_embed]

theorem U_mul (g h : Mat v) (x : P.H) : P.U (g*h) x = P.U g (P.U h x) := by
  refine P.dense.induction_on x
    (isClosed_eq (P.U (g*h)).continuous ((P.U g).continuous.comp (P.U h).continuous)) ?_
  intro f
  simp [U_embed]

theorem U_onto (g : Mat v) : Function.Surjective (P.U g) := fun x =>
  ⟨P.U g⁻¹ x,by rw [← U_mul,mul_inv_cancel,U_one]⟩

def π : Mat v →* (P.H ≃ₗᵢ[ℂ] P.H) where
  toFun g := LinearIsometryEquiv.ofSurjective (P.U g) (P.U_onto g)
  map_one' := by ext x; exact P.U_one x
  map_mul' g h := by ext x; exact P.U_mul g h x

theorem π_embed (g : Mat v) (f : P.smooth) :
    P.π g (P.embed f) = P.embed (P.translate g f) := P.U_embed g f

theorem act_mul (g h : Mat v) (x : P.H) :
    P.π (g*h) x = P.π g (P.π h x) := P.U_mul g h x

theorem act_unit (g : Mat v) : P.π g P.unit = P.scalar • P.embed (P.translate g P.seed) := by
  rw [unit,vector,map_smul,π_embed]

theorem act_level (k : Mat v) (h : k ∈ levelP v) : P.π k P.unit = P.unit := by
  have he : P.translate k P.seed = P.seed := Subtype.ext (funext fun g => P.standard_right g k h)
  rw [act_unit,he]
  rfl

end Param

end
end Level23.Adelic.Principal
