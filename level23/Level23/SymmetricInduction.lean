module
public import Level23.ArtinInduced
public import Level23.MonomialBasis

/-! Induction for any surjective action on three letters. We transport
the explicit eigenspace, using a fixed copy of the group of order six. -/
@[expose] public section
open Representation Level23.Monomial
namespace Level23.Artin.SymmetricInduction
open CubicInduction
noncomputable section

variable {Γ : Type*} [Group Γ] (σ : Γ →* S)
def relabel : G ≃* S := MulEquiv.ofBijective perm perm_bij

def q : Γ →* G := relabel.symm.toMonoidHom.comp σ

@[simp] theorem perm_q (g : Γ) : perm (q σ g) = σ g := relabel.apply_symm_apply _

theorem onto (hσ : Function.Surjective σ) : Function.Surjective (q σ) :=
  relabel.symm.surjective.comp hσ

def alternating : Subgroup Γ := H.comap (q σ)

theorem index (hσ : Function.Surjective σ) : (alternating σ).index = 2 := by
  rw [alternating, H.index_comap_of_surjective (onto σ hσ), index_H]

theorem mem (g : Γ) :
    g ∈ alternating σ ↔ σ g = 1 ∨ σ g = rot ∨ σ g = rot * rot := by
  change q σ g ∈ H ↔ _
  rw [← perm_q σ g, ← perm_a, ← map_mul, ← map_one perm, perm_bij.1.eq_iff,
    perm_bij.1.eq_iff, perm_bij.1.eq_iff]
  refine ⟨three _, ?_⟩
  rintro (he|he|he) <;> rw [he]
  · exact H.one_mem
  · exact a_mem
  · exact H.mul_mem a_mem a_mem

def character : alternating σ →* ℂ := chi.comp ((q σ).subgroupComap H)

theorem order (hσ : Function.Surjective σ) : orderOf (character σ) = 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime
  · ext h
    rw [MonoidHom.pow_apply]
    exact (MonoidHom.pow_apply chi 3 ((q σ).subgroupComap H h)).symm.trans
      (DFunLike.congr_fun chi_cubed _)
  · intro hn
    obtain ⟨x,hx⟩ := onto σ hσ a
    let s : alternating σ := ⟨x, show q σ x ∈ H from hx.symm ▸ a_mem⟩
    have hs : (q σ).subgroupComap H s = ⟨a, a_mem⟩ := Subtype.ext hx
    apply z_primitive.ne_one (by decide)
    rw [← chi_a, ← hs]
    exact DFunLike.congr_fun hn s

theorem rho_eq : rho.comp (q σ) = complexStd σ := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  change complexStd perm (q σ g) v = _
  rw [complexStd_apply, complexStd_apply, perm_q]

theorem induced (hσ : Function.Surjective σ) :
    Nonempty ((ind (alternating σ).subtype (line (character σ))).Equiv (complexStd σ)) := by
  rw [← rho_eq]
  exact Monomial.pullback chi rho (q σ) (onto σ hσ) v hv r
    (fun g => (hr g).exists) CubicInduction.b hb

theorem classify (hσ : Function.Surjective σ) :
    (complexStd σ).IsIrreducible ∧ (alternating σ).index = 2 ∧
     ∃ ψ : alternating σ →* ℂ, orderOf ψ = 3 ∧
       Nonempty ((ind (alternating σ).subtype (line ψ)).Equiv (complexStd σ)) :=
  ⟨complexStd_irreducible σ hσ, index σ hσ, character σ, order σ hσ, induced σ hσ⟩

end
end Level23.Artin.SymmetricInduction
