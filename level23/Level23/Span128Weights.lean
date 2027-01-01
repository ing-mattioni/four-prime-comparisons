module
public import Level23.Span128Cyclo
public import Level23.CellTwistSimple

/-! Regularity for all integral powers of the torus character, including
negative ones. The full faithfulness comparison is linear on Hom spaces
and applies to unequal weights as well as equal ones. -/
@[expose] public section
open scoped Classical
namespace Level23.LineB.Density
noncomputable section
open Artin Tate Representation MvPolynomial

variable {Γ k V W : Type*} [Group Γ] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k Γ V) (σ : Representation k Γ W)

def weight (j : ℤ) : Representation k (Γ × kˣ) V :=
  twist ρ (MonoidHom.fst _ _) ((Units.coeHom k).comp ((MonoidHom.snd Γ kˣ)^j))

theorem weight_apply (j : ℤ) (a : Γ × kˣ) (v : V) :
    weight ρ j a v = a.2.val ^ j • ρ a.1 v := by
  change (((MonoidHom.snd Γ kˣ)^j) a).val • ρ a.1 v = _
  rw [MonoidHom.zpow_apply,Units.val_zpow_eq_zpow_val]
  rfl

omit [Group Γ] in
theorem regular_power (j : ℤ) :
    ∃ p : MvPolynomial (Option (Option Γ)) k, ∀ a : Γ × kˣ,
      eval (coordinates a) p = a.2.val ^ j := by
  cases j with
  | ofNat n =>
    exact ⟨X none ^ n,fun a => by
      rw [map_pow,eval_X]
      change _ = _ ^ (n : ℤ)
      rw [zpow_natCast]; rfl⟩
  | negSucc n =>
    exact ⟨X (some none) ^ (n+1),fun a => by
      rw [map_pow,eval_X,zpow_negSucc,← inv_pow]; rfl⟩

variable [Finite Γ]

theorem regular_weight (j : ℤ) : Regular coordinates (weight ρ j) := by
  intro v φ
  let := Fintype.ofFinite Γ
  obtain ⟨p,hp⟩ := regular_power (Γ := Γ) (k := k) j
  refine ⟨p * ∑ g : Γ, C (φ (ρ g v)) * X (some (some g)),fun a => ?_⟩
  rw [map_mul,hp,weight_apply,map_smul,smul_eq_mul]
  congr 1
  simp only [map_sum,map_mul,eval_C,eval_X,coordinates,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

variable (q : Absolute →* Γ) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k)

omit [Finite Γ] in
theorem weight_comp (j : ℕ) :
    (weight ρ j).comp (joint q ℓ i) = twist ρ q (power ℓ j i) := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  change weight ρ j (joint q ℓ i g) v = power ℓ j i g • ρ (q g) v
  rw [weight_apply,zpow_natCast,power_eq]
  rfl

variable [CharZero k]

def weightHom (hq : Function.Surjective q) (j r : ℤ) :
    IntertwiningMap (weight ρ j) (weight σ r) ≃ₗ[k]
    IntertwiningMap ((weight ρ j).comp (joint q ℓ i)) ((weight σ r).comp (joint q ℓ i)) :=
  restrictHom (cyclo_dense q ℓ i hq) (regular_weight ρ j) (regular_weight σ r)

theorem weight_simple (hq : Function.Surjective q) (j : ℤ) :
    IsIrreducible ((weight ρ j).comp (joint q ℓ i)) ↔ ρ.IsIrreducible := by
  rw [irreducible_iff (cyclo_dense q ℓ i hq) (regular_weight ρ j)]
  exact twist_irreducible_iff ρ _ _ (fun g => ⟨(g,1),rfl⟩)

/-- Distinct integer weights are orthogonal, even after restriction to Galois. -/
theorem weight_orthogonal (hq : Function.Surjective q) {j r : ℤ} (hne : j ≠ r)
    (T : IntertwiningMap ((weight ρ j).comp (joint q ℓ i))
      ((weight σ r).comp (joint q ℓ i))) : T = 0 := by
  let t : kˣ := Units.mk0 2 (by norm_num)
  have ht : t.val ^ j ≠ t.val ^ r := by
    intro he
    have hu : (2 : ℚ)^j = 2^r := by
      apply (algebraMap ℚ k).injective
      rw [map_zpow₀,map_zpow₀,map_ofNat]
      exact he
    exact hne ((zpow_right_strictMono₀ (show (1:ℚ) < 2 by norm_num)).injective hu)
  have h := (intertwines_iff (cyclo_dense q ℓ i hq) (regular_weight ρ j)
    (regular_weight σ r) T.toLinearMap).mp (IntertwiningMap.isIntertwining _ _ T)
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have he := h (1,t) v
  simp only [weight_apply,map_one,Module.End.one_apply,map_smul] at he
  have hz : (t.val^j - t.val^r) • T.toLinearMap v = 0 := by
    rw [sub_smul,he,sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht)

end
end Level23.LineB.Density
