module
public import Level23.SplBridgeRestricted

/-! Characteristic polynomial of an involution from the dimensions of
invariants and their complement, in arbitrary rank. -/
@[expose] public section
open Module Polynomial Representation
namespace Level23.LineB.Local
noncomputable section

variable {G k W : Type*} [Group G] [Field k]
  [AddCommGroup W] [Module k W] (ρ : Representation k G W) (c : G)

theorem inv_iff (x : W) : x ∈ inv ρ (Subgroup.zpowers c) ↔ ρ c x = x := by
  refine ⟨fun h => h ⟨c,Subgroup.mem_zpowers c⟩,?_⟩
  intro hx
  let S : Subgroup G := {
    carrier := {g | ρ g x = x}
    one_mem' := by change ρ 1 x = x; rw [map_one]; rfl
    mul_mem' := by
      intro g h hg hh
      change ρ (g*h) x = x
      rw [map_mul,End.mul_apply,show ρ h x = x from hh]
      exact hg
    inv_mem' := by
      intro g hg
      change ρ g⁻¹ x = x
      conv_lhs => rw [← show ρ g x = x from hg]
      rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one]
      rfl
  }
  exact fun g => (show Subgroup.zpowers c ≤ S from Subgroup.zpowers_le.mpr hx) g.property

def plus : End k W := (2 : k)⁻¹ • (1 + ρ c)

variable [CharZero k]

theorem plus_proj (hc : c * c = 1) :
    LinearMap.IsProj (inv ρ (Subgroup.zpowers c)) (plus ρ c) := by
  constructor
  · intro x
    rw [inv_iff,plus,LinearMap.smul_apply,LinearMap.add_apply,End.one_apply,
      map_smul,map_add,← End.mul_apply,← map_mul,hc,map_one,End.one_apply,add_comm]
  intro x hx
  rw [plus,LinearMap.smul_apply,LinearMap.add_apply,End.one_apply,(inv_iff ρ c x).mp hx,
    ← two_smul k,inv_smul_smul₀ (by norm_num : (2:k) ≠ 0)]

theorem plus_ker (x : W) (he : plus ρ c x = 0) : ρ c x = - x := by
  rw [plus,LinearMap.smul_apply,LinearMap.add_apply,End.one_apply,
    smul_eq_zero_iff_right (by norm_num : (2:k)⁻¹ ≠ 0)] at he
  exact eq_neg_of_add_eq_zero_right he

variable [FiniteDimensional k W]

omit [CharZero k] in
theorem charpoly_neg_one :
    (-1 : End k W).charpoly = (X+1)^finrank k W := by
  have h := LinearMap.charpoly_sub_smul (0 : End k W) 1
  simpa only [one_smul,zero_sub,LinearMap.charpoly_zero,Polynomial.pow_comp,
    Polynomial.X_comp,Polynomial.C_1] using h

theorem parity (hc : c * c = 1) :
    (ρ c).charpoly = (X-1)^finrank k (inv ρ (Subgroup.zpowers c)) *
      (X+1)^(finrank k W - finrank k (inv ρ (Subgroup.zpowers c))) := by
  let U := inv ρ (Subgroup.zpowers c)
  let Z := LinearMap.ker (plus ρ c)
  let e : (U × Z) ≃ₗ[k] W := Submodule.prodEquivOfIsCompl U Z (plus_proj ρ c hc).isCompl
  let F : End k (U × Z) := (1 : End k U).prodMap (-1 : End k Z)
  have he : e.conj F = ρ c := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    change y.1.val + -y.2.val = ρ c (y.1.val + y.2.val)
    rw [map_add,(inv_iff ρ c _).mp y.1.property,plus_ker ρ c _ y.2.property]
  have hr : finrank k W = finrank k U + finrank k Z :=
    e.finrank_eq.symm.trans finrank_prod
  rw [← he,LinearEquiv.charpoly_conj]
  unfold F
  have hz : finrank k W - finrank k (inv ρ (Subgroup.zpowers c)) = finrank k Z := by
    change finrank k W - finrank k U = _
    rw [hr,Nat.add_sub_cancel_left]
  rw [LinearMap.charpoly_prodMap,LinearMap.charpoly_one,charpoly_neg_one,hz]

end
end Level23.LineB.Local
