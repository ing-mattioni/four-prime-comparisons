module
public import Level23.UnitaryGram
public import Level23.UnitaryPlaces

/-!
The restricted Hilbert tensor product, presented by its total family of
elementary tensors of local cyclic translates. Their Gram kernel uses
the local Hilbert spaces, including the factor at the infinite place.
-/
@[expose] public section
open scoped ComplexConjugate
namespace Level23.Adelic.Automorphic.Tensor
open Form
noncomputable section

abbrev Y := petersson.H
abbrev Yreal := petersson.localSpace realInc.range
abbrev Yp (v : Place) := petersson.localSpace (embedP v).range

/-- All generating vectors, global and local, are normalized in the same norm. -/
def scalar : ℂ := (‖petersson.vector‖ : ℂ)⁻¹

theorem scalar_ne_zero : scalar ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr petersson.vector_ne_zero))

def orbit (g : G A) : Y := scalar • petersson.π g petersson.vector

def realVector (g : G ℝ) : Yreal :=
  ⟨orbit (realInc g), Yreal.smul_mem _ (petersson.local_contains _ _ ⟨g,rfl⟩)⟩

def primeVector (v : Place) (g : G (localRing v)) : Yp v :=
  ⟨orbit (embedP v g), (Yp v).smul_mem _ (petersson.local_contains _ _ ⟨g,rfl⟩)⟩

theorem orbit_inner (g h : G A) :
    inner ℂ (orbit g) (orbit h) = petersson.unitCoeff (g⁻¹*h) := by
  have he : inner ℂ (petersson.π g petersson.vector) (petersson.π h petersson.vector) =
      inner ℂ petersson.vector (petersson.π (g⁻¹*h) petersson.vector) := by
    rw [← (petersson.π g).inner_map_map petersson.vector
      (petersson.π (g⁻¹*h) petersson.vector),← mul_act,mul_inv_cancel_left]
  rw [orbit,orbit,inner_smul_left,inner_smul_right,he,unitCoeff,
    inner_self_eq_norm_sq_to_K,scalar,map_inv₀,Complex.conj_ofReal,div_eq_mul_inv,
    ← mul_assoc,← sq,mul_comm,inv_pow]
  rfl

theorem real_inner (g h : G ℝ) :
    inner ℂ (realVector g) (realVector h) =
      petersson.unitCoeff (realInc (g⁻¹*h)) := by
  rw [map_mul,map_inv]
  exact orbit_inner _ _

theorem prime_inner (v : Place) (g h : G (localRing v)) :
    inner ℂ (primeVector v g) (primeVector v h) =
      petersson.localCoeff v (g⁻¹*h) := by
  rw [localCoeff,map_mul,map_inv]
  exact orbit_inner _ _

theorem restricted (g : G A) :
    ∀ᶠ v in Filter.cofinite, primeVector v (atP v (finitePart g)) = primeVector v 1 := by
  filter_upwards [finite_regular (finitePart g)] with v hv
  apply Subtype.ext
  change orbit (embedP v (atP v (finitePart g))) = orbit (embedP v 1)
  rw [orbit,orbit,petersson.fixedP v _ hv,map_one,map_one]
  rfl

/-- The Gram matrix of pure tensors, computed as a product of local
inner products. Only finitely many factors differ from one. -/
def kernel (g h : G A) : ℂ :=
  inner ℂ (realVector (arch g)) (realVector (arch h)) *
    ∏' v, inner ℂ (primeVector v (atP v (finitePart g))) (primeVector v (atP v (finitePart h)))

theorem gram_formula (g h : G A) : inner ℂ (orbit g) (orbit h) = kernel g h := by
  rw [orbit_inner,global_matrix_coefficient,kernel,real_inner]
  simp only [map_mul,map_inv,prime_inner]

def productKernel : Gram.Kernel (G A) := Gram.ofFamily kernel orbit gram_formula

/-- The separated completion of finite sums of elementary tensors. -/
abbrev Product := productKernel.Space

def pureVector (g : G A) : Product := productKernel.generator g

def assemble : Product →ₗᵢ[ℂ] Y :=
  (productKernel.synth orbit gram_formula).fromCompletion

theorem assemble_pure (g : G A) : assemble (pureVector g) = orbit g :=
  productKernel.synth_generator orbit gram_formula g

theorem assemble_onto : Function.Surjective assemble := by
  let W := LinearMap.range assemble.toLinearMap
  have hc : IsClosed (W : Set Y) := assemble.isometry.isClosedEmbedding.isClosed_range
  have he : ∀ g, petersson.π g petersson.vector ∈ W := by
    intro g
    refine ⟨scalar⁻¹ • pureVector g,?_⟩
    change assemble _ = _
    rw [map_smul,assemble_pure,orbit,smul_smul,inv_mul_cancel₀ scalar_ne_zero,one_smul]
  exact LinearMap.range_eq_top.mp (petersson.cyclic W hc he)

def equivalence : Product ≃ₗᵢ[ℂ] Y :=
  LinearIsometryEquiv.ofSurjective assemble assemble_onto

end
end Level23.Adelic.Automorphic.Tensor
