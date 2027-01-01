module
public import Level23.SplBridgeWeight

/-! A multiplicative version of the finite test. Only the linear
coefficient of each tested product of normalized polynomials is read. -/
@[expose] public section
open Module Representation Polynomial NumberField
open scoped Classical
namespace Level23.LineB.Character
noncomputable section

variable {G k V C : Type*} [Group G] [Field k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

def linear (B : G → Polynomial k) (g : G) := -(B g).coeff 1

structure PolynomialBound (B : G → Polynomial k) (r : ℕ) : Prop where
  constant : ∀ g, (B g).coeff 0 = 1
  rank : TraceBound (linear B) r

def reciprocal (ρ : Representation k G V) (g : G) := (ρ g).charpoly.reverse

theorem linear_reciprocal (ρ : Representation k G V) :
    linear (reciprocal ρ) = ρ.character := by
  funext g
  let b := Module.finBasis k V
  rw [linear,reciprocal,← LinearMap.charpoly_toMatrix (ρ g) b,Matrix.reverse_charpoly,
    Matrix.coeff_charpolyRev_eq_neg_trace,neg_neg,character,LinearMap.trace_eq_matrix_trace _ b]

theorem determinant_bound (ρ : Representation k G V) :
    PolynomialBound (reciprocal ρ) (finrank k V) := by
  constructor
  · intro g
    rw [reciprocal,← LinearMap.charpoly_toMatrix (ρ g) (Module.finBasis k V),
      Matrix.reverse_charpoly,coeff_zero_eq_eval_zero,Matrix.eval_charpolyRev]
  rw [linear_reciprocal]
  exact trace_bound ρ

omit [Group G] in
theorem product (A : Multiset C) (B : C → G → Polynomial k)
    (hc : ∀ i ∈ A, ∀ g, (B i g).coeff 0 = 1) (g : G) :
    ((A.map (fun i => B i g)).prod).coeff 0 = 1 ∧
    -((A.map (fun i => B i g)).prod).coeff 1 = (A.map (fun i => linear (B i))).sum g := by
  induction A using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons a A ih =>
    obtain ⟨h0,h1⟩ := ih (fun i hi => hc i (Multiset.mem_cons_of_mem hi))
    have ha := hc a (Multiset.mem_cons_self _ _) g
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,Pi.add_apply]
    rw [mul_coeff_zero,ha,h0,one_mul,mul_coeff_one,ha,h0,one_mul,mul_one,← h1]
    exact ⟨rfl,by rw [linear]; ring⟩

theorem sum_of_test (ρ : Representation k G V)
    (A : Multiset C) (B : C → G → Polynomial k)
    (hc : ∀ i ∈ A, ∀ g, (B i g).coeff 0 = 1) {g : G}
    (h : (reciprocal ρ g).coeff 1 = ((A.map (fun i => B i g)).prod).coeff 1) :
    ρ.character g = (A.map (fun i => linear (B i))).sum g := by
  rw [← linear_reciprocal,linear,h]
  exact (product A B hc g).2

end
end Level23.LineB.Character
