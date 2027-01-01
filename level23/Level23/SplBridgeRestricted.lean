module
public import Level23.SplBridgeSylvester

/-! A choice-free local polynomial for a representation and a subgroup. -/
@[expose] public section
open Module Representation
namespace Level23.LineB.Local
noncomputable section

variable {G k V W : Type*} [Group G] [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [FiniteDimensional k V] [FiniteDimensional k W]
  (ρ : Representation k G W) (I : Subgroup G)

abbrev inv := Representation.invariants (ρ.comp I.subtype)

def factor (g : G) (hg : ∀ x ∈ inv ρ I, ρ g x ∈ inv ρ I) : Polynomial k :=
  ((ρ g).restrict hg).charpoly.reverse

theorem on_fixed (a : V →ₗ[k] inv ρ I) (j : inv ρ I →ₗ[k] V)
    (hj : a.comp j = LinearMap.id)
    (T : End k V) (g : G) (hg : ∀ x ∈ inv ρ I, ρ g x ∈ inv ρ I)
    (h : T.comp j = j.comp ((ρ g).restrict hg)) :
    (T * (j.comp a)).charpoly.reverse = factor ρ I g hg :=
  on_image a j hj T ((ρ g).restrict hg) h

theorem factor_independent {g h : G} (hg : ∀ x ∈ inv ρ I, ρ g x ∈ inv ρ I)
    (hh : ∀ x ∈ inv ρ I, ρ h x ∈ inv ρ I) (he : g⁻¹ * h ∈ I) :
    factor ρ I g hg = factor ρ I h hh := by
  suffices H : (ρ g).restrict hg = (ρ h).restrict hh by rw [factor,factor,H]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx : ρ (g⁻¹ * h) x.val = x.val := x.property ⟨_,he⟩
  change ρ g x.val = ρ h x.val
  conv_lhs => rw [← hx]
  rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left]

end
end Level23.LineB.Local
