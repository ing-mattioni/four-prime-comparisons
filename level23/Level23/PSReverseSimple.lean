module
public import Level23.PSReverseSmooth

/-! Algebraic simplicity and admissibility also hold in the reversed
model at the conductor prime. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical
namespace Level23.Adelic.Principal
noncomputable section

def reverseRep : Representation ℂ (Mat place23) reverseSmooth where
  toFun := reverseTranslate
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    exact congrArg f.val (mul_one g)
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact congrArg f.val (mul_assoc x g h).symm

theorem reverse_irreducible (W : Submodule ℂ reverseSmooth)
    (hw : ∀ g, ∀ f ∈ W, reverseTranslate g f ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let P := parameter place23
  let V := W.map P.reverseEquiv.toLinearMap
  have hv (g : Mat place23) : ∀ x ∈ V, P.translate g x ∈ V := by
    rintro _ ⟨f,hf,rfl⟩
    refine ⟨centre place23 g.det • reverseTranslate g f, W.smul_mem _ (hw _ _ hf),?_⟩
    change P.reverseEquiv (_ • _) = P.translate g (P.reverseEquiv f)
    rw [map_smul,P.reverse_intertwines,smul_smul,centre_mul_self,one_smul]
  rcases P.smooth_irreducible V hv with h|h
  · left
    apply bot_unique
    intro f hf
    have hm : P.reverseEquiv f ∈ V := ⟨_,hf,rfl⟩
    rw [h,Submodule.mem_bot] at hm
    exact (Submodule.mem_bot ℂ).mpr (P.reverseEquiv.injective
      (hm.trans (map_zero P.reverseEquiv).symm))
  right
  apply top_unique
  intro f _
  have hm : P.reverseEquiv f ∈ V := by rw [h]; exact Submodule.mem_top
  obtain ⟨x,hx,he⟩ := hm
  rwa [← P.reverseEquiv.injective he]

theorem reverseRep_irreducible : reverseRep.IsIrreducible := by
  let _ : Nontrivial reverseSmooth := by
    let P := parameter place23
    refine ⟨P.reverseEquiv.symm P.seed,0,fun h => ?_⟩
    have hz : P.seed = 0 := by
      rw [← P.reverseEquiv.apply_symm_apply P.seed,h,map_zero]
    exact P.vector_ne ((congrArg P.embed hz).trans (map_zero P.embed))
  let _ : Nontrivial (Subrepresentation reverseRep) := by
    refine ⟨⊥,⊤,fun h => ?_⟩
    exact (bot_ne_top : (⊥ : Submodule ℂ reverseSmooth) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  have he := reverse_irreducible W.toSubmodule (fun g _ h => W.apply_mem_toSubmodule g h)
  exact Subrepresentation.toSubmodule_injective (he.resolve_left
    (fun h => hW (Subrepresentation.toSubmodule_injective h)))

def reverseInvariants (U : Subgroup (Mat place23)) : Submodule ℂ reverseSmooth where
  carrier := {f | ∀ k ∈ U, reverseTranslate k f = f}
  add_mem' := by
    intro f h hf hh k hk
    rw [map_add,hf k hk,hh k hk]
  zero_mem' := fun _ _ => map_zero _
  smul_mem' := by
    intro c f hf k hk
    rw [map_smul,hf k hk]

theorem reverse_admissible (U : Subgroup (Mat place23)) (h : IsOpen (U : Set (Mat place23))) :
    FiniteDimensional ℂ (reverseInvariants U) := by
  obtain ⟨s,hs⟩ := finite_cells U h
  let T : reverseInvariants U →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun f x => f.val.val x.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine FiniteDimensional.of_injective (V₂ := ↥s → ℂ) T ?_
  intro f g he
  apply Subtype.ext
  apply Subtype.ext
  funext y
  obtain ⟨b,x,k,hb,hk,rfl⟩ := hs y
  have hc : f.val.val x.val = g.val.val x.val := congrFun he x
  rw [f.val.property.2 b hb,g.val.property.2 b hb]
  change reverseFactor b * (reverseTranslate k f.val).val x.val =
    reverseFactor b * (reverseTranslate k g.val).val x.val
  rw [f.property _ hk,g.property _ hk,hc]

private def reverseKernel : Subgroup (Mat place23) where
  carrier := {k | centre place23 k.det = 1}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change centre place23 x.det = 1 at hx
    change centre place23 y.det = 1 at hy
    change centre place23 (x*y).det = 1
    rw [map_mul,map_mul,hx,hy,one_mul]
  inv_mem' {x} hx := by
    change centre place23 x.det = 1 at hx
    have he := map_mul (centre place23) x⁻¹.det x.det
    rw [← map_mul,inv_mul_cancel,map_one,map_one,hx,mul_one] at he
    exact he.symm

theorem reverse_smooth_open (f : reverseSmooth) :
    ∃ U : Subgroup (Mat place23), IsOpen (U : Set (Mat place23)) ∧ f ∈ reverseInvariants U := by
  let P := parameter place23
  obtain ⟨U,hU,hf⟩ := P.smooth_open (P.reverseEquiv f)
  refine ⟨U ⊓ reverseKernel,hU.inter (reverse_lc.isOpen_fiber 1),?_⟩
  intro k hk
  apply P.reverseEquiv.injective
  change _ = P.reverseEquiv f
  rw [P.reverse_intertwines,show centre place23 k.det = 1 from hk.2,one_smul]
  exact Subtype.ext (funext fun g => hf g k hk.1)

end
end Level23.Adelic.Principal
