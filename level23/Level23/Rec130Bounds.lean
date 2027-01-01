module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A rank obstruction to decomposing a simple realization into several
positive-rank blocks. The dimension of the block algebra must drop
strictly when even one off-diagonal block is missing. -/

@[expose] public section
namespace Level23.LineB.Baez

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {r : ℕ} (d : Fin r → ℕ)

theorem blocks_dim :
    Module.finrank k (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k) = ∑ i, d i ^ 2 := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one,pow_two]

theorem length_one (h : 0 < Module.finrank k V) (hp : ∀ i, 0 < d i)
    (hs : ∑ i, d i = Module.finrank k V)
    (hle : Module.finrank k (Module.End k V) ≤
      Module.finrank k (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k)) :
    r = 1 := by
  have hr : 0 < r := by
    by_contra! he
    have hz : r = 0 := by omega
    subst r
    simp at hs
    omega
  by_contra hn
  have hr' : 1 < r := by omega
  have hlt (i : Fin r) : d i < Module.finrank k V := by
    have : ∃ j : Fin r, j ≠ i := by
      by_cases hi : i.val = 0
      · exact ⟨⟨1,hr'⟩,fun e => by have h1 := congrArg Fin.val e; simp [hi] at h1⟩
      · exact ⟨⟨0,hr⟩,fun e => hi (congrArg Fin.val e.symm)⟩
    obtain ⟨j,hj⟩ := this
    rw [← hs]
    exact Finset.single_lt_sum hj (Finset.mem_univ _) (Finset.mem_univ _) (hp j)
      (fun a _ _ => (hp a).le)
  have he : ∑ i, d i ^ 2 < ∑ i, d i * Module.finrank k V := by
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0,hr⟩,Finset.mem_univ _⟩ (fun i _ => ?_)
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (hlt i) (hp i)
  rw [← Finset.sum_mul,hs] at he
  rw [blocks_dim] at hle
  change Module.finrank k (V →ₗ[k] V) ≤ _ at hle
  rw [Module.finrank_linearMap] at hle
  exact he.not_ge hle

end Level23.LineB.Baez
