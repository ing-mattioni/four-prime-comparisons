module
public import Level23.CellArtDet

/-! Pullback along a surjection followed by a scalar twist preserves
the entire lattice of subrepresentations. No dimension assumption is needed. -/
@[expose] public section
namespace Level23.LineB.Tate
noncomputable section

variable {k G H V : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (q : H →* G) (χ : H →* k)

theorem untwist_apply (g : H) (x : V) :
    χ g⁻¹ • twist ρ q χ g x = ρ (q g) x := by
  change χ g⁻¹ • χ g • ρ (q g) x = _
  rw [smul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]

def twistLattice (hq : Function.Surjective q) :
    Subrepresentation (twist ρ q χ) ≃o Subrepresentation ρ where
  toFun W := ⟨W.toSubmodule,by
    intro g x hx
    obtain ⟨h,rfl⟩ := hq g
    rw [← untwist_apply ρ q χ h]
    exact W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule _ hx)⟩
  invFun W := ⟨W.toSubmodule,fun g _ hx =>
    W.toSubmodule.smul_mem (χ g) (W.apply_mem_toSubmodule (q g) hx)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by rfl

theorem twist_irreducible_iff (hq : Function.Surjective q) :
    (twist ρ q χ).IsIrreducible ↔ ρ.IsIrreducible :=
  (twistLattice ρ q χ hq).isSimpleOrder_iff

theorem twist_part (hq : Function.Surjective q) (W : Subrepresentation ρ) :
    ((twistLattice ρ q χ hq).symm W).toRepresentation = twist W.toRepresentation q χ :=
  rfl

theorem twist_part_irreducible_iff (hq : Function.Surjective q) (W : Subrepresentation ρ) :
    ((twistLattice ρ q χ hq).symm W).toRepresentation.IsIrreducible ↔
      W.toRepresentation.IsIrreducible := by
  exact twist_irreducible_iff W.toRepresentation q χ hq

theorem twist_commutes_iff {U : Type*} [AddCommGroup U] [Module k U]
    (σ : Representation k G U) (hq : Function.Surjective q) (T : V →ₗ[k] U) :
    (∀ g x, T (twist ρ q χ g x) = twist σ q χ g (T x)) ↔
    (∀ g x, T (ρ g x) = σ g (T x)) := by
  constructor
  · intro h g x
    obtain ⟨y,rfl⟩ := hq g
    rw [← untwist_apply ρ q χ y,map_smul,h,untwist_apply]
  · intro h g x
    change T (χ g • ρ (q g) x) = χ g • σ (q g) (T x)
    rw [map_smul,h]

end
end Level23.LineB.Tate
