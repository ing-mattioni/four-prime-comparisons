module
public import Level23.UniPSTwist

/-! Smooth vectors in the determinant twist and descent of unitary equivalence. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section
open Principal (Mat sections normalizedInduction compactInner)

def kernelDet (v : Place) [Spec v] : Subgroup (Mat v) where
  carrier := {g | centre v g.det = 1}
  one_mem' := by change centre v (1 : Mat v).det = 1; rw [map_one,map_one]
  mul_mem' {g h} hg hh := by
    change centre v g.det = 1 at hg
    change centre v h.det = 1 at hh
    change centre v (g*h).det = 1
    rw [map_mul,map_mul,hg,hh,one_mul]
  inv_mem' {g} hg := by
    change centre v g.det = 1 at hg
    change centre v (g⁻¹).det = 1
    have hi := map_mul (centre v) (g⁻¹).det g.det
    rw [← map_mul,inv_mul_cancel,map_one,map_one,hg,mul_one] at hi
    exact hi.symm

theorem kernelDet_open (v : Place) [Spec v] :
    IsOpen (kernelDet v : Set (Mat v)) :=
  (reverse_lc (v := v)).isOpen_fiber 1

variable {v : Place} [Spec v]
namespace Param
variable (P : Param v)

theorem twist_smooth (x : P.H) :
    (∃ K : Subgroup (Mat v), IsOpen (K : Set (Mat v)) ∧ ∀ k ∈ K, P.twist k x = x) ↔
      x ∈ LinearMap.range P.embed := by
  rw [← P.smooth_vectors]
  constructor
  · rintro ⟨K,hK,hx⟩
    refine ⟨K ⊓ kernelDet v,hK.inter (kernelDet_open v),fun k hk => ?_⟩
    have := hx k hk.1
    rwa [P.twist_apply,show centre v k.det = 1 from hk.2,one_smul] at this
  · rintro ⟨K,hK,hx⟩
    refine ⟨K ⊓ kernelDet v,hK.inter (kernelDet_open v),fun k hk => ?_⟩
    rw [P.twist_apply,show centre v k.det = 1 from hk.2,one_smul,hx k hk.1]

theorem interchange_twist (hv : bad v) (U : P.H ≃ₗᵢ[ℂ] P.H)
    (he : ∀ g x, U (P.twist g x) = P.π g (U x)) : P.Interchange := by
  let j := P.embed.comp (P.reverseEquiv hv).toLinearMap
  refine P.interchange_of_unitary P.twist j (P.injective.comp (P.reverseEquiv hv).injective)
    (fun f h => (P.inner_embed _ _).trans (P.reverse_isometry hv f h)) ?_ ?_ U he
  · intro g f
    change P.twist g (P.embed (P.reverseEquiv hv f)) =
      P.embed (P.reverseEquiv hv (normalizedInduction P.second P.first g f))
    rw [P.reverse_intertwines hv,map_smul,P.twist_apply,P.π_embed]
  · intro x
    rw [P.twist_smooth]
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨(P.reverseEquiv hv).symm f,congrArg P.embed ((P.reverseEquiv hv).apply_symm_apply _)⟩
    · rintro ⟨f,rfl⟩
      exact ⟨P.reverseEquiv hv f,rfl⟩

end Param
end
end Level23.Adelic.Uniform
