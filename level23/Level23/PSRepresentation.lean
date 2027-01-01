module
public import Level23.PSIrreducible
public import Mathlib.RepresentationTheory.Irreducible

/-! The smooth principal series as a Mathlib representation. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical
namespace Level23.Adelic.Principal.Param
noncomputable section

variable {v : Place} (P : Param v)

def smoothRep : Representation ℂ (Mat v) P.smooth where
  toFun := P.translate
  map_one' := LinearMap.ext P.translate_one
  map_mul' g h := LinearMap.ext (P.translate_mul g h)

theorem smoothRep_irreducible : P.smoothRep.IsIrreducible := by
  let _ : Nontrivial P.smooth :=
    ⟨P.seed,0,fun h => P.vector_ne ((congrArg P.embed h).trans (map_zero P.embed))⟩
  let _ : Nontrivial (Subrepresentation P.smoothRep) := by
    refine ⟨⊥,⊤,fun h => ?_⟩
    exact (bot_ne_top : (⊥ : Submodule ℂ P.smooth) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  have he := P.smooth_irreducible W.toSubmodule (fun g _ h => W.apply_mem_toSubmodule g h)
  exact Subrepresentation.toSubmodule_injective (he.resolve_left
    (fun h => hW (Subrepresentation.toSubmodule_injective h)))

theorem smooth_commutant (T : P.smooth →ₗ[ℂ] P.smooth)
    (ht : ∀ g f, T (P.translate g f) = P.translate g (T f)) :
    ∃ c : ℂ, ∀ f, T f = c • f := by
  let c := (T P.seed).val 1
  have hk (g k : Mat v) (hk : k ∈ levelP v) :
      (T P.seed).val (g*k) = (T P.seed).val g := by
    rw [← translate_apply,← ht,P.seed_fixed _ hk]
  have hs : T P.seed = c • P.seed :=
    Subtype.ext (funext fun x => P.fixed_unique _ (T P.seed).property hk x)
  let S := T - c • LinearMap.id
  have he : LinearMap.ker S = ⊤ := by
    apply P.seed_total
    intro g
    change T (P.translate g P.seed) - c • P.translate g P.seed = 0
    rw [ht,hs,map_smul,sub_self]
  refine ⟨c,fun f => sub_eq_zero.mp ?_⟩
  exact (show f ∈ LinearMap.ker S by rw [he]; exact Submodule.mem_top)

end
end Level23.Adelic.Principal.Param
