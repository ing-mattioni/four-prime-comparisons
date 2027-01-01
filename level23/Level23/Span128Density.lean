module
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Restriction along a Zariski dense homomorphism, in arbitrary affine coordinates.
The density input is the vanishing criterion for *all* coordinate polynomials.
Invariants, stable subspaces and morphisms are detected at the subgroup.
Neither the source nor the target of an intertwiner needs to have finite dimension. -/

@[expose] public section

namespace Level23.LineB.Density
noncomputable section
open Representation MvPolynomial

variable {k G H ι V W : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Every polynomial over k vanishing on x(q(H)) vanishes on x(G). -/
def Dense (q : H →* G) (x : G → ι → k) : Prop :=
  ∀ p : MvPolynomial ι k, (∀ h, eval (x (q h)) p = 0) → ∀ g, eval (x g) p = 0

/-- All matrix coefficients are polynomial in the coordinates x. For an
affine group one can include the inverse determinant among these coordinates. -/
def Regular (x : G → ι → k) (ρ : Representation k G V) : Prop :=
  ∀ v : V, ∀ φ : Module.Dual k V, ∃ p : MvPolynomial ι k, ∀ g, eval (x g) p = φ (ρ g v)

variable {q : H →* G} {x : G → ι → k} {ρ : Representation k G V} {σ : Representation k G W}

theorem dense_of_surjective (hq : Function.Surjective q) (x : G → ι → k) :
    Dense q x := by
  intro p hp g
  obtain ⟨h,rfl⟩ := hq g
  exact hp h

/-- Detection works for each vector separately, even for an arbitrary test subspace. -/
theorem orbit_mem (hd : Dense q x) (hρ : Regular x ρ) (M : Submodule k V) (v : V) :
    (∀ h, ρ (q h) v ∈ M) ↔ ∀ g, ρ g v ∈ M := by
  refine ⟨fun h g => ?_,fun h a => h (q a)⟩
  suffices ρ g v ∈ M.dualAnnihilator.dualCoannihilator by
    rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at this
  apply (Submodule.mem_dualCoannihilator _).mpr
  intro φ hφ
  obtain ⟨p,hp⟩ := hρ v φ
  rw [← hp]
  exact hd p (fun a => (hp _).trans ((Submodule.mem_dualAnnihilator _).mp hφ _ (h a))) g

theorem orbit_span (hd : Dense q x) (hρ : Regular x ρ) (v : V) :
    Submodule.span k (Set.range fun h => ρ (q h) v) =
      Submodule.span k (Set.range fun g => ρ g v) := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨h,rfl⟩
    exact ⟨q h,rfl⟩
  · rintro _ ⟨g,rfl⟩
    exact (orbit_mem hd hρ (Submodule.span k (Set.range fun h => ρ (q h) v)) v).mp (fun h => Submodule.subset_span ⟨h,rfl⟩) g

/-- Stable subspaces coincide, preserving inclusion in both directions. -/
def lattice (hd : Dense q x) (hρ : Regular x ρ) :
    Subrepresentation (ρ.comp q) ≃o Subrepresentation ρ where
  toFun M := ⟨M.toSubmodule,fun g v hv =>
    (orbit_mem hd hρ _ v).mp (fun h => M.apply_mem_toSubmodule h hv) g⟩
  invFun M := ⟨M.toSubmodule,fun h _ hv => M.apply_mem_toSubmodule (q h) hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by rfl

theorem irreducible_iff (hd : Dense q x) (hρ : Regular x ρ) :
    IsIrreducible (ρ.comp q) ↔ ρ.IsIrreducible :=
  (lattice hd hρ).isSimpleOrder_iff

theorem intertwines_iff (hd : Dense q x) (hρ : Regular x ρ) (hσ : Regular x σ)
    (T : V →ₗ[k] W) :
    (∀ h v, T (ρ (q h) v) = σ (q h) (T v)) ↔ ∀ g v, T (ρ g v) = σ g (T v) := by
  refine ⟨fun h g v => ?_,fun h a => h (q a)⟩
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro φ
  obtain ⟨p,hp⟩ := hρ v (φ.comp T)
  obtain ⟨r,hr⟩ := hσ (T v) φ
  have he (a) : eval (x a) (p-r) = φ (T (ρ a v) - σ a (T v)) := by
    rw [map_sub,hp,hr,map_sub,LinearMap.comp_apply]
  rw [← he]
  exact hd (p-r) (fun a => by rw [he,h,sub_self,map_zero]) g

/-- Restriction is fully faithful on the regular representations. -/
def restrictHom (hd : Dense q x) (hρ : Regular x ρ) (hσ : Regular x σ) :
    IntertwiningMap ρ σ ≃ₗ[k] IntertwiningMap (ρ.comp q) (σ.comp q) where
  toFun f := f.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (fun h => IntertwiningMap.isIntertwining ρ σ f (q h))
  invFun f := f.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((intertwines_iff hd hρ hσ f.toLinearMap).mp (IntertwiningMap.isIntertwining _ _ f))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end
end Level23.LineB.Density
