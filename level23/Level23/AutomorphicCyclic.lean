module
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.Finiteness.Basic

/-!
For any representation, the orbit of a nonzero vector generates a cyclic
subrepresentation. Its group algebra module is finitely generated, hence has
a maximal proper submodule. The resulting simple quotient contains the
nonzero image of the original vector. Everything here is algebraic.
-/
@[expose] public section

open scoped MonoidAlgebra
open Representation
namespace Level23.Cyclic
noncomputable section

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (v : V)

/-- The subrepresentation spanned by the orbit of a vector. -/
def orbit : Subrepresentation ρ where
  toSubmodule := Submodule.span k (Set.range fun g => ρ g v)
  apply_mem_toSubmodule g w hw := by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h,rfl⟩ := hx
      exact Submodule.subset_span ⟨g*h,by simp⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

abbrev space := (orbit ρ v).toSubmodule

abbrev action : Representation k G (space ρ v) := (orbit ρ v).toRepresentation

def gen : space ρ v :=
  ⟨v,Submodule.subset_span (s := Set.range fun g => ρ g v) ⟨1,by simp⟩⟩

theorem action_apply (g : G) (w : space ρ v) :
    (action ρ v g w).val = ρ g w.val := rfl

theorem orbit_induction {P : V → Prop} (translate : ∀ g, P (ρ g v))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ a : k, ∀ x, P x → P (a • x)) (w : space ρ v) : P w.val := by
  obtain ⟨x,hx⟩ := w
  change x ∈ Submodule.span k (Set.range fun g => ρ g v) at hx
  change P x
  induction hx using Submodule.span_induction with
  | mem w hw => obtain ⟨g,rfl⟩ := hw; exact translate g
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul a x _ hx => exact smul a x hx

theorem span_generator :
    Submodule.span k[G] { (action ρ v).asModuleEquiv.symm (gen ρ v) } = ⊤ := by
  let σ := action ρ v
  let S := Submodule.span k[G] {σ.asModuleEquiv.symm (gen ρ v)}
  let N := Subrepresentation.ofSubmodule' (ρ := σ) S
  have hv : gen ρ v ∈ N := by
    change σ.asModuleEquiv.symm (gen ρ v) ∈ S
    exact Submodule.subset_span (Set.mem_singleton _)
  apply top_unique
  intro x _
  change σ.asModuleEquiv x ∈ N
  obtain ⟨w, hw⟩ := σ.asModuleEquiv x
  change w ∈ Submodule.span k (Set.range fun g => ρ g v) at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨g,rfl⟩ := hw
    exact N.apply_mem_toSubmodule g hv
  | zero => exact N.toSubmodule.zero_mem
  | add x y _ _ hx hy => exact N.toSubmodule.add_mem hx hy
  | smul a x _ hx => exact N.toSubmodule.smul_mem a hx

theorem exists_maximal (hv : v ≠ 0) :
    ∃ S : Submodule k[G] (action ρ v).asModule, IsCoatom S := by
  let σ := action ρ v
  have hn : σ.asModuleEquiv.symm (gen ρ v) ≠ 0 := by
    rw [ne_eq,LinearEquiv.map_eq_zero_iff]
    exact fun h => hv (congrArg Subtype.val h)
  let : Nontrivial σ.asModule := ⟨_,_,hn⟩
  let : Module.Finite k[G] σ.asModule := Module.finite_def.mpr
    ((span_generator ρ v) ▸ Submodule.fg_span_singleton (R := k[G])
      (σ.asModuleEquiv.symm (gen ρ v)))
  obtain ⟨S,hS,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule k[G] σ.asModule)).resolve_left
    bot_ne_top
  exact ⟨S,hS⟩

variable (S : Submodule k[G] (action ρ v).asModule)

abbrev target := RestrictScalars k k[G] ((action ρ v).asModule ⧸ S)

abbrev quotient :=
  Representation.ofModule (k := k) (G := G) ((action ρ v).asModule ⧸ S)

set_option backward.isDefEq.respectTransparency false in
theorem irreducible (hS : IsCoatom S) : (quotient ρ v S).IsIrreducible :=
  (isSimpleModule_iff_irreducible_ofModule _).mp (isSimpleModule_iff_isCoatom.mpr hS)

/-- Projection as an intertwining map of representations over the original field. -/
def projection : (action ρ v).IntertwiningMap (quotient ρ v S) where
  toLinearMap := {
    toFun := fun x => S.mkQ ((action ρ v).asModuleEquiv.symm x)
    map_add' := by intro x y; rw [map_add,map_add]; rfl
    map_smul' := by
      intro c x
      rw [asModuleEquiv_symm_map_smul,map_smul]
      rfl
  }
  isIntertwining' := by
    intro g
    apply LinearMap.ext
    intro x
    let σ := action ρ v
    change S.mkQ (σ.asModuleEquiv.symm (σ g x)) =
      MonoidAlgebra.of k G g • S.mkQ (σ.asModuleEquiv.symm x)
    rw [asModuleEquiv_symm_map_rho,map_smul]

theorem surjective : Function.Surjective (projection ρ v S) :=
  S.mkQ_surjective.comp (action ρ v).asModuleEquiv.symm.surjective

theorem image_ne_zero (hS : IsCoatom S) : projection ρ v S (gen ρ v) ≠ 0 := by
  intro hx
  have hm : (action ρ v).asModuleEquiv.symm (gen ρ v) ∈ S :=
    (Submodule.Quotient.mk_eq_zero S).mp hx
  apply hS.1
  apply top_unique
  rw [← span_generator ρ v]
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm)

end
end Level23.Cyclic
