module
public import Level23.Span128Realization
public import Mathlib.Algebra.Polynomial.BigOperators

/-! Effectivity survives subquotients. We recover the exponent as the
degree of a polynomial on the torus, even when the subquotient is only
given on the absolute Galois side. -/
@[expose] public section
open scoped Classical
namespace Level23.LineB.Density
noncomputable section
open Artin Representation Tate Polynomial

variable {Γ k V : Type*} [Group Γ] [Field k] [AddCommGroup V] [Module k V]
    {R : Representation k (Γ × kˣ) V} {r : ℕ}

def Effective (R : Representation k (Γ × kˣ) V) (r : ℕ) : Prop :=
  ∀ v : V, ∀ φ : Module.Dual k V, ∃ p : Polynomial k, p.natDegree ≤ r ∧
    ∀ t : kˣ, p.eval t.val = φ (R (1,t) v)

theorem Effective.part (h : Effective R r) (M : Subrepresentation R) :
    Effective M.toRepresentation r := by
  intro v φ
  obtain ⟨ψ,rfl⟩ := φ.exists_extend
  exact h v.val ψ

theorem Effective.quotient (h : Effective R r) (M : Subrepresentation R) :
    Effective M.quotient r := by
  intro v φ
  obtain ⟨w,rfl⟩ := M.toSubmodule.mkQ_surjective v
  exact h w (φ.comp M.toSubmodule.mkQ)

theorem degree_torus [CharZero k] [Nontrivial V] {ρ : Representation k Γ V} {j : ℤ}
    (h : Effective (weight ρ j) r) : ∃ d : Fin (r+1), (d.val : ℤ) = j := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero k hv
  obtain ⟨p,hp,e⟩ := h v φ
  have E (u : kˣ) : p.eval u.val = u.val ^ j * φ v := by
    rw [e,weight_apply,map_one,Module.End.one_apply,map_smul,smul_eq_mul]
  have hn : ∃ d, p.coeff d ≠ 0 := by
    by_contra! h
    have hz : p = 0 := Polynomial.ext fun d => by rw [h,Polynomial.coeff_zero]
    have he := E 1
    rw [hz,eval_zero,Units.val_one,one_zpow,one_mul] at he
    exact hφ he.symm
  obtain ⟨d,hd⟩ := hn
  have hle : d ≤ r := (le_of_not_gt fun e => hd (coeff_eq_zero_of_natDegree_lt e)).trans hp
  refine ⟨⟨d,Nat.lt_succ_iff.mpr hle⟩,?_⟩
  let t : kˣ := Units.mk0 2 (by norm_num)
  have he : p.comp (C t.val * X) = C (t.val^j) * p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : k))).mono
    intro x hx
    let u : kˣ := Units.mk0 x hx.2
    change eval u.val _ = eval u.val _
    rw [eval_comp,eval_mul,eval_C,eval_X,← Units.val_mul,E,eval_mul,eval_C,E,
      Units.val_mul,mul_zpow,mul_assoc]
  have hc : (p.comp (C t.val * X)).coeff d = (C (t.val^j) * p).coeff d := by rw [he]
  rw [coeff_dilate,coeff_C_mul] at hc
  have hq : (2 : ℚ)^(d : ℤ) = 2^j := by
    apply (algebraMap ℚ k).injective
    rw [map_zpow₀,map_zpow₀,map_ofNat,zpow_natCast]
    exact mul_right_cancel₀ hd hc
  exact (zpow_right_strictMono₀ (show (1:ℚ) < 2 by norm_num)).injective hq

theorem effective_total {A B U : Type} [Group A] [Field B] [AddCommGroup U] [Module B U]
    (ρ : Representation B A U) (s : ℕ) : Effective (total ρ s) s := by
  intro v φ
  let u (j : Fin (s+1)) := LinearMap.single B (fun _ : Fin (s+1) => U) j
  refine ⟨∑ j, monomial j.val (φ (u j (v j))),?_,fun t => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _
      (fun j _ => (natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt))
  rw [eval_finsetSum]
  have h (j : Fin (s+1)) :
      (monomial j.val (φ (u j (v j)))).eval t.val = φ (u j (total ρ s (1,t) v j)) := by
    change _ = φ (u j (weight ρ j.val (1,t) (v j)))
    rw [eval_monomial,weight_apply,map_one,Module.End.one_apply,zpow_natCast,
      map_smul,map_smul,smul_eq_mul,mul_comm]
  simp_rw [h]
  rw [← map_sum]
  exact congrArg φ (LinearMap.sum_single_apply (fun _ : Fin (s+1) => U) (total ρ s (1,t) v))

end
end Level23.LineB.Density
