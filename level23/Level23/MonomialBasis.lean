module
public import Level23.Monomial
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.GroupTheory.Index

/-! A coordinate model of induction in every finite index. A choice of representatives
is arbitrary, including the representative of the trivial coset. -/
@[expose] public section
open Representation
namespace Level23.Monomial
noncomputable section

variable {G k ι : Type*} [Group G] [Field k] {H : Subgroup G}

structure Chart (H : Subgroup G) (ι : Type*) where
  r : ι → G
  cover : ∀ g : G, ∃! i, ∃ h : H, g = r i * h.val

namespace Chart

def quotient (H : Subgroup G) : Chart H (G ⧸ H) where
  r := Quotient.out
  cover g := by
    refine ⟨(g : G ⧸ H), ?_, ?_⟩
    · have h : (g : G ⧸ H).out⁻¹ * g ∈ H :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
      exact ⟨⟨_, h⟩, (mul_inv_cancel_left _ _).symm⟩
    · rintro i ⟨h, rfl⟩
      rw [QuotientGroup.mk_mul_of_mem _ h.property, QuotientGroup.out_eq']

variable (D : Chart H ι) (χ : H →* k)

def idx (g : G) : ι := (D.cover g).exists.choose
def part (g : G) : H := (D.cover g).exists.choose_spec.choose

theorem decompose (g : G) : g = D.r (D.idx g) * (D.part g).val :=
  (D.cover g).exists.choose_spec.choose_spec

theorem idx_mul (i : ι) (h : H) : D.idx (D.r i * h.val) = i :=
  (D.cover _).unique ⟨D.part _, D.decompose _⟩ ⟨h,rfl⟩

theorem part_mul (i : ι) (h : H) : D.part (D.r i * h.val) = h := by
  have he := D.decompose (D.r i * h.val)
  rw [D.idx_mul] at he
  exact Subtype.ext (mul_left_cancel he.symm)

variable [Fintype ι]
open scoped Classical

def col (g : G) : ι → k := χ (D.part g) • Pi.basisFun k ι (D.idx g)

theorem col_mul (i : ι) (h : H) :
    D.col χ (D.r i * h.val) = χ h • Pi.basisFun k ι i := by
  rw [col, D.idx_mul, D.part_mul]

@[simp] theorem col_rep (i : ι) : D.col χ (D.r i) = Pi.basisFun k ι i := by
  simpa using D.col_mul χ i 1

theorem col_right (g : G) (h : H) :
    D.col χ (g * h.val) = χ h • D.col χ g := by
  obtain ⟨i,u,rfl⟩ := (D.cover g).exists
  rw [mul_assoc, ← Subgroup.coe_mul, D.col_mul, D.col_mul, map_mul, mul_smul, smul_comm]

def action (g : G) : Module.End k (ι → k) :=
  (Pi.basisFun k ι).constr k (fun i => D.col χ (g * D.r i))

theorem action_basis (g : G) (i : ι) :
    D.action χ g (Pi.basisFun k ι i) = D.col χ (g * D.r i) :=
  (Pi.basisFun k ι).constr_basis k _ i

theorem action_col (g u : G) : D.action χ g (D.col χ u) = D.col χ (g * u) := by
  obtain ⟨i,h,rfl⟩ := (D.cover u).exists
  rw [D.col_mul, map_smul, D.action_basis, ← mul_assoc, D.col_right]

def model : Representation k G (ι → k) where
  toFun := D.action χ
  map_one' := by
    apply (Pi.basisFun k ι).ext
    intro i
    rw [D.action_basis, one_mul, D.col_rep]
    rfl
  map_mul' g h := by
    apply (Pi.basisFun k ι).ext
    intro i
    rw [Module.End.mul_apply, D.action_basis, D.action_basis, D.action_col, mul_assoc]

theorem model_col (g u : G) : D.model χ g (D.col χ u) = D.col χ (g * u) :=
  D.action_col χ g u

def toModel : (ind H.subtype (line χ)).Equiv (D.model χ) :=
  orbitEquiv χ _ (D.col χ 1)
    (fun h => by rw [D.model_col, mul_one]; simpa using D.col_right χ 1 h)
    D.r (fun g => (D.cover g).exists) (Pi.basisFun k ι)
    (fun i => by rw [D.model_col, mul_one, D.col_rep])

include D in
theorem dimension : Module.finrank k (IndV H.subtype (line χ)) = Fintype.card ι := by
  rw [(D.toModel χ).toLinearEquiv.finrank_eq, Module.finrank_pi]

theorem entry (g : G) (i j : ι) :
    LinearMap.toMatrix (Pi.basisFun k ι) (Pi.basisFun k ι) (D.model χ g) j i =
      if D.idx (g * D.r i) = j then χ (D.part (g * D.r i)) else 0 := by
  rw [LinearMap.toMatrix_apply]
  change (Pi.basisFun k ι).repr (D.action χ g (Pi.basisFun k ι i)) j = _
  rw [D.action_basis, col, map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_apply]

theorem trace (g : G) :
    LinearMap.trace k _ (D.model χ g) = ∑ i,
      if D.idx (g * D.r i) = i then χ (D.part (g * D.r i)) else 0 := by
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k ι)]
  simp only [Matrix.trace, Matrix.diag_apply, D.entry]

end Chart
end
end Level23.Monomial
