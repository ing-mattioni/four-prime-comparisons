module
public import Level23.PSNorm

/-! Hilbert completion of all locally constant normalized Borel sections. -/
@[expose] public section
open NumberField IsDedekindDomain UniformSpace
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSH (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

namespace Param
variable (P : Param v)

def Pre (P : Param v) := ↥P.smooth

instance : AddCommGroup P.Pre := inferInstanceAs (AddCommGroup P.smooth)
instance : Module ℂ P.Pre := inferInstanceAs (Module ℂ P.smooth)
def idPre : P.smooth ≃ₗ[ℂ] P.Pre := LinearEquiv.refl ℂ P.smooth

@[instance_reducible] def core : InnerProductSpace.Core ℂ P.Pre where
  inner f h := P.pair (P.idPre.symm f) (P.idPre.symm h)
  conj_inner_symm f h := P.pair_conj _ _
  add_left f h w := P.pair_add _ _ _
  smul_left f h a := P.pair_smul _ _ _
  re_inner_nonneg f := avg_nonneg v _ (P.idPre.symm f).property.1.continuous
  definite f hf := by
    by_contra hn
    have h := P.pair_pos (P.idPre.symm f) (by simpa using hn)
    change P.pair (P.idPre.symm f) (P.idPre.symm f) = 0 at hf
    rw [hf] at h
    exact lt_irrefl _ h

instance : NormedAddCommGroup P.Pre := P.core.toNormedAddCommGroup
instance : InnerProductSpace ℂ P.Pre := InnerProductSpace.ofCore P.core.toCore

abbrev H := Completion P.Pre

def embed : P.smooth →ₗ[ℂ] P.H :=
  (Completion.toComplₗᵢ : P.Pre →ₗᵢ[ℂ] P.H).toLinearMap.comp P.idPre.toLinearMap

theorem inner_embed (f h : P.smooth) :
    inner ℂ (P.embed f) (P.embed h) = P.pair f h :=
  Completion.inner_coe (P.idPre f) (P.idPre h)

theorem injective : Function.Injective P.embed :=
  (Completion.toComplₗᵢ : P.Pre →ₗᵢ[ℂ] P.H).injective.comp P.idPre.injective

theorem dense : DenseRange P.embed :=
  (Completion.denseRange_coe (α := P.Pre)).comp P.idPre.surjective.denseRange
    (Completion.continuous_coe P.Pre)

def seed : P.smooth := ⟨P.standard,P.standard_mem⟩
def vector : P.H := P.embed P.seed

theorem vector_ne : P.vector ≠ 0 := by
  intro h
  have he : P.seed = 0 := P.injective (h.trans (map_zero P.embed).symm)
  have hh := congrArg (fun f : P.smooth => f.val 1) he
  change P.standard 1 = 0 at hh
  simp [P.standard_one] at hh

def scalar : ℂ := (‖P.vector‖ : ℂ)⁻¹
def unit : P.H := P.scalar • P.vector
theorem scalar_ne : P.scalar ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr P.vector_ne))

theorem norm_unit : ‖P.unit‖ = 1 := by
  rw [unit,scalar,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr P.vector_ne)]

end Param

end
end Level23.Adelic.Principal
