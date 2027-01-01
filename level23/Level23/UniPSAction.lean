module
public import Level23.UniPSSection

/-! Unitary action on the completion of normalized smooth induction for the maximal compact integral. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter UniformSpace
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section
open Principal (Mat diag_ne tri_mul tri_inv tri_diag evalChar evalChar_mul evalChar_coe
  avgK avg_conj avg_add avg_smul avg_pos avg_nonneg avg_invariant integral_cell up down big_chart
  ball_cyclic finite_cells)

local instance factUniPSAction (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place} [Spec v]

namespace Param
variable (P : Param v)

def translate (g : Mat v) : P.smooth →ₗ[ℂ] P.smooth where
  toFun f := ⟨fun x => f.val (x*g), P.smooth_trans f.property g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate_apply (g x : Mat v) (f : P.smooth) :
    (P.translate g f).val x = f.val (x*g) := rfl

@[simp] theorem translate_one (f : P.smooth) : P.translate 1 f = f := by
  ext x
  rw [translate_apply,mul_one]

@[simp] theorem translate_mul (g h : Mat v) (f : P.smooth) :
    P.translate (g*h) f = P.translate g (P.translate h f) := by
  ext x
  rw [translate_apply,translate_apply,translate_apply,mul_assoc]

def pair (f h : P.smooth) : ℂ := avgK v (fun k => conj (f.val k) * h.val k)

theorem pair_conj (f h : P.smooth) : conj (P.pair h f) = P.pair f h := by
  rw [pair,← avg_conj,pair]
  simp only [map_mul,starRingEnd_self_apply,mul_comm]

theorem pair_add (f h w : P.smooth) : P.pair (f+h) w = P.pair f w + P.pair h w := by
  unfold pair
  simp only [Submodule.coe_add,Pi.add_apply,map_add,add_mul]
  exact avg_add _ _ _ (f.property.1.continuous.star.mul w.property.1.continuous)
    (h.property.1.continuous.star.mul w.property.1.continuous)

theorem pair_smul (f h : P.smooth) (a : ℂ) : P.pair (a • f) h = conj a * P.pair f h := by
  unfold pair
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    map_mul,mul_assoc]
  exact avg_smul _ _ _

theorem pair_pos (f : P.smooth) (h : f ≠ 0) : 0 < (P.pair f f).re := by
  obtain ⟨x,hx⟩ : ∃ x, f.val x ≠ 0 := by
    by_contra! hh
    exact h (Subtype.ext (funext hh))
  obtain ⟨b,k,hb,hk,rfl⟩ := integral_cell x
  rw [f.property.2 b hb] at hx
  exact avg_pos v _ f.property.1.continuous k hk (right_ne_zero_of_mul hx)

theorem pair_density (f h : P.smooth) (b : Mat v) (hb : b 1 0 = 0) (g : Mat v) :
    conj (f.val (b*g)) * h.val (b*g) =
      (‖b 0 0‖ : ℂ) / (‖b 1 1‖ : ℂ) * (conj (f.val g) * h.val g) := by
  have hz : conj (Principal.multiplier P.first P.second b) * Principal.multiplier P.first P.second b =
      (‖b 0 0‖ : ℂ) / (‖b 1 1‖ : ℂ) := P.factor_sq hb
  rw [f.property.2 b hb,h.property.2 b hb,map_mul,← hz]
  ring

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
end Level23.Adelic.Uniform
