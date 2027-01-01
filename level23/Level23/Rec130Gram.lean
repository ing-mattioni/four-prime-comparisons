module
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A rank bound from a factorization of the trace pairing.
No representation law is needed for the blocks B. -/
@[expose] public section
open scoped MonoidAlgebra
namespace Level23.LineB.Baez

variable {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) {r : ℕ} (d : Fin r → ℕ)
    (B : ∀ i, G → Matrix (Fin (d i)) (Fin (d i)) k)

theorem gram_bound (surj : Function.Surjective ρ.asAlgebraHom)
    (test : ∀ x : k[G], (∀ g : G, LinearMap.trace k V (ρ.asAlgebraHom x * ρ g) = 0) →
      ρ.asAlgebraHom x = 0)
    (gram : ∀ g h : G, LinearMap.trace k V (ρ (g * h)) = ∑ i, (B i g * B i h).trace) :
    Module.finrank k (Module.End k V) ≤
      Module.finrank k (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k) := by
  let T : k[G] →ₗ[k] (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k) :=
    { toFun := fun x => Finsupp.linearCombination k (fun g i => B i g) x.coeff
      map_add' := fun x y => map_add _ x.coeff y.coeff
      map_smul' := fun a x => map_smul _ a x.coeff }
  have hT (g : G) (a : k) : T (MonoidAlgebra.single g a) = fun i => a • B i g := by
    change Finsupp.linearCombination k (fun g i => B i g) (Finsupp.single g a) = _
    rw [Finsupp.linearCombination_single]
    rfl
  have pairing (x : k[G]) (h : G) :
      LinearMap.trace k V (ρ.asAlgebraHom x * ρ h) = ∑ i, (T x i * B i h).trace := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add,add_mul,map_add,hx,hy,map_add]
      simp only [Pi.add_apply,add_mul,Matrix.trace_add,Finset.sum_add_distrib]
    | single g a =>
      rw [Representation.asAlgebraHom_single,smul_mul_assoc,map_smul,← map_mul,gram,hT]
      simp only [smul_mul_assoc,Matrix.trace_smul,Finset.smul_sum]
  obtain ⟨S,hS⟩ := ρ.asAlgebraHom.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr surj)
  apply LinearMap.finrank_le_finrank_of_injective (f := T.comp S)
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have he : ρ.asAlgebraHom (S f) = f := LinearMap.congr_fun hS f
  refine he.symm.trans (test (S f) ?_)
  intro g
  change T (S f) = 0 at hf
  rw [pairing,hf]
  simp

end Level23.LineB.Baez
