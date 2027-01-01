/- The orbit map adapts the tensor lift in Mathlib.RepresentationTheory.Induced,
Copyright (c) 2025 Amelia Livingston, licensed under Apache 2.0. -/
module
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
A concrete criterion for a representation to be induced from a character.
We use Mathlib's coinvariant construction, including its inverse convention
on coset representatives. Neither the group nor the coset space needs to
be finite.
-/
@[expose] public section
open Representation
namespace Level23.Monomial
noncomputable section

variable {G k V ι : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]
  {H : Subgroup G} (χ : H →* k) (ρ : Representation k G V)

def line : Representation k H k := (Algebra.lmul k k).toMonoidHom.comp χ

@[simp] theorem line_apply (h : H) (x : k) : line χ h x = χ h * x := rfl

/-- The orbit map from the induced module, for a given eigenvector. -/
def orbitMap (v : V) (hv : ∀ h : H, ρ h v = χ h • v) :
    (ind H.subtype (line χ)).IntertwiningMap ρ where
  toLinearMap := Coinvariants.lift _
    (TensorProduct.lift <| (Finsupp.lift _ _ _ fun g : G =>
      ρ g⁻¹ ∘ₗ (LinearMap.id : k →ₗ[k] k).smulRight v) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
    (by
      intro h
      ext g
      simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply]
      simp [ofMulAction_single, mul_inv_rev, ← hv])
  isIntertwining' := by intro g; ext; simp

theorem orbitMap_mk (v : V) (hv : ∀ h : H, ρ h v = χ h • v) (g : G) (a : k) :
    orbitMap χ ρ v hv (IndV.mk H.subtype (line χ) g a) = a • ρ g⁻¹ v := by
  change (orbitMap χ ρ v hv).toLinearMap _ = _
  simp [orbitMap]

theorem mk_shift (h : H) (g : G) (a : k) :
    IndV.mk H.subtype (line χ) ((h : G)⁻¹ * g) a =
      χ h • IndV.mk H.subtype (line χ) g a := by
  have he := Coinvariants.mk_inv_tmul ((leftRegular k G).comp H.subtype) (line χ)
    (.single g 1) a h
  rw [← map_smul, smul_eq_mul]
  simpa [IndV.mk, ofMulAction_single] using he

/-- An orbit basis proves induction from the eigencharacter. Only covering
by the listed cosets is needed. Their disjointness follows from the basis. -/
def orbitEquiv (v : V) (hv : ∀ h : H, ρ h v = χ h • v)
    (r : ι → G) (hr : ∀ g : G, ∃ i, ∃ h : H, g = r i * h)
    (b : Module.Basis ι k V) (hb : ∀ i, b i = ρ (r i) v) :
    (ind H.subtype (line χ)).Equiv ρ := by
  let f := (orbitMap χ ρ v hv).toLinearMap
  let l := b.constr k (fun i => IndV.mk H.subtype (line χ) (r i)⁻¹ 1)
  have hl (i : ι) : l (b i) = IndV.mk H.subtype (line χ) (r i)⁻¹ 1 :=
    b.constr_basis k _ i
  have hf (g : G) : f (IndV.mk H.subtype (line χ) g 1) = ρ g⁻¹ v := by
    exact (orbitMap_mk χ ρ v hv g 1).trans (one_smul _ _)
  have hfl : f ∘ₗ l = LinearMap.id := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, hl, hf, inv_inv, LinearMap.id_apply, hb]
  have hlf : l ∘ₗ f = LinearMap.id := by
    apply IndV.hom_ext
    intro g
    apply LinearMap.ext_ring
    change l (f (IndV.mk H.subtype (line χ) g 1)) = IndV.mk H.subtype (line χ) g 1
    rw [hf]
    obtain ⟨i,h,he⟩ := hr g⁻¹
    rw [he, map_mul, Module.End.mul_apply, hv, map_smul, map_smul, ← hb, hl]
    rw [show g = (h : G)⁻¹ * (r i)⁻¹ by simpa using congrArg Inv.inv he, mk_shift]
  exact Representation.Equiv.mk (LinearEquiv.ofLinearMap f l hfl hlf)
    (orbitMap χ ρ v hv).isIntertwining'

/-- Inflation along a surjection preserves monomiality. -/
theorem pullback {D : Type*} [Group D] (q : D →* G) (hq : Function.Surjective q)
    (v : V) (hv : ∀ h : H, ρ h v = χ h • v)
    (r : ι → G) (hr : ∀ g : G, ∃ i, ∃ h : H, g = r i * h)
    (b : Module.Basis ι k V) (hb : ∀ i, b i = ρ (r i) v) :
    Nonempty ((ind (H.comap q).subtype (line (χ.comp (q.subgroupComap H)))).Equiv (ρ.comp q)) := by
  choose s hs using hq
  refine ⟨orbitEquiv _ _ v (fun h => hv (q.subgroupComap H h)) (fun i => s (r i)) ?_ b ?_⟩
  · intro d
    obtain ⟨i,h,he⟩ := hr (q d)
    refine ⟨i, ⟨(s (r i))⁻¹ * d, ?_⟩, by simp⟩
    change q _ ∈ H
    simp [hs, he]
  · intro i
    simp [hs, hb]

end
end Level23.Monomial
