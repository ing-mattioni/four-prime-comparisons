module
public import Level23.UnitaryForm

/-! Extension of every right translation to a unitary of the Petersson completion. -/
@[expose] public section
open UniformSpace
namespace Level23.Adelic.Automorphic.Form
noncomputable section

variable (B : Form)

/-- Right translations preserve the pre-Hilbert norm. -/
def preAct (g : G A) : B.Pre →ₗᵢ[ℂ] B.Pre where
  toLinearMap := B.idPre.toLinearMap.comp ((action g).comp B.idPre.symm.toLinearMap)
  norm_map' f := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) f]
    exact congrArg (fun z : ℂ => Real.sqrt z.re)
      (B.invariant (B.idPre.symm f) (B.idPre.symm f) g)

def U (g : G A) : B.H →ₗᵢ[ℂ] B.H := (B.preAct g).completion

theorem U_embed (g : G A) (f : space) : B.U g (B.embed f) = B.embed (action g f) :=
  (B.preAct g).completion_apply_coe (B.idPre f)

theorem U_one (x : B.H) : B.U 1 x = x := by
  refine B.dense.induction_on x (isClosed_eq (B.U 1).continuous continuous_id) ?_
  intro f
  simp [U_embed]

theorem U_mul (g h : G A) (x : B.H) : B.U (g*h) x = B.U g (B.U h x) := by
  refine B.dense.induction_on x
    (isClosed_eq (B.U (g*h)).continuous ((B.U g).continuous.comp (B.U h).continuous)) ?_
  intro f
  simp [U_embed]

theorem U_onto (g : G A) : Function.Surjective (B.U g) := fun x =>
  ⟨B.U g⁻¹ x,by rw [← U_mul,mul_inv_cancel,U_one]⟩

/-- The unitary representation of the full adelic general linear group. -/
def π : G A →* (B.H ≃ₗᵢ[ℂ] B.H) where
  toFun g := LinearIsometryEquiv.ofSurjective (B.U g) (B.U_onto g)
  map_one' := by ext x; exact B.U_one x
  map_mul' g h := by ext x; exact B.U_mul g h x

theorem π_embed (g : G A) (f : space) : B.π g (B.embed f) = B.embed (action g f) :=
  B.U_embed g f

theorem π_vector (g : G A) : B.π g B.vector = B.embed (action g generator) :=
  B.π_embed g generator

theorem matrix_coeff (g : G A) (f h : space) :
    inner ℂ (B.embed f) (B.π g (B.embed h)) = B.B f (action g h) := by
  rw [π_embed,inner_embed]

end
end Level23.Adelic.Automorphic.Form
