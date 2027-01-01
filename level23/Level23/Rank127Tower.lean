module
public import Level23.Rank127Input

/-! Conditional global comparison, in every rank, for every Tate power
and every embedding. One and the same weight-zero partner is used across
all ℓ and j once the complex coefficient embedding has been fixed. -/
@[expose] public section
open NumberField Module Polynomial Level23.Artin Level23.Reciprocity Level23.Cell
open scoped Classical ComplexConjugate
namespace Level23.LineB.Rank127
noncomputable section

open Corner Tate
local notation "Qbar" => AlgebraicClosure ℚ

variable (A : Catalogue)
  (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
  {Y k : Type} [Field k] [NumberField k]
  [Fintype Y] [DecidableEq Y] {σ : Gal(F/ℚ) →* Equiv.Perm Y}
  (P : Piece σ k) (u : k →+* ℂ) (a b : ℕ)

def arithmetic (j : ℕ) : Factors where
  poly p := (eulerPolynomial F P j p).map u
  scale s := (conductor (valuation F P) : ℂ)^(s/2) * gamma a b (s - j)

variable {a b} {π : A.Object}

theorem arithmetic_data (hz : WeightZero A (P.extend u).rep π)
    (a b j : ℕ) : arithmetic F P u a b j = full (A.data π) (A.level π) a b j := by
  rw [level_data A F P u hz]
  unfold arithmetic full
  congr 1
  funext p
  simp only [tate,finite_data A F P u hz,eulerPolynomial,Polynomial.map_comp,
    Polynomial.map_mul,map_C,map_X,map_pow u,map_natCast u]

variable [Algebra F Qbar]

structure Tower (a b : ℕ) (π : A.Object) : Prop where
  cusp : A.unitaryCusp π
  dim : A.rank π = P.degree
  parity : Parities F P a b
  absolute : AllAdic F P u a b
  level : A.level π = conductor (valuation F P)
  positive : 0 < A.level π
  finite : ∀ j, factors F P u a b j = tate (A.data π) j
  centered : ∀ j, (∃ f Λ, Continuation j (factors F P u a b j) f Λ) ∧
    ∀ f Λ, Continuation j (factors F P u a b j) f Λ → ∀ s : ℂ,
      normal f s = (A.data π).ordinary (A.valid π cusp) (s - (weight j : ℂ)/2) ∧
      normal Λ s = (A.data π).completed (A.valid π cusp) (s - (weight j : ℂ)/2)
  uncentered : ∀ j, (∃ f Λ, Continuation j (arithmetic F P u a b j) f Λ) ∧
    ∀ f Λ, Continuation j (arithmetic F P u a b j) f Λ → ∀ s : ℂ,
      normal f s = (A.data π).ordinary (A.valid π cusp) (s - (weight j : ℂ)/2) ∧
      normal Λ s = adjust (A.level π) (weight j) *
        (A.data π).completed (A.valid π cusp) (s - (weight j : ℂ)/2)

theorem tower (hz : WeightZero A (P.extend u).rep π) (hp : Parities F P a b) :
    Tower A F P u a b π := by
  have hc := level_data A F P u hz
  have hpos : 0 < A.level π := hc.symm ▸ conductor_pos (valuation_finite F P)
  refine ⟨hz.cusp,hz.dim.trans (P.rank_extend u),hp,all_adic F P u hp,hc,hpos,
    all_data A F P u hz hp,?_,?_⟩
  · intro j
    rw [all_data A F P u hz hp j]
    exact exact_shift (A.valid π hz.cusp) j
  intro j
  rw [arithmetic_data A F P u hz a b j]
  exact full_shift hpos (gamma_data A F P u hz hp) (A.valid π hz.cusp) j

theorem level_integer (h : Tower A F P u a b π) {N j : ℕ}
    (hn : HasConductor F P j N) : A.level π = N := by
  rw [h.level]
  exact conductor_of_artin F P u ((conductor_equiv F P j u N).mp hn)

theorem absolute_factor_match (h : Tower A F P u a b π)
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : k →+* PadicAlgCl ℓ)
    (τ : PadicAlgCl ℓ →+* ℂ) (hu : τ.comp ι = u) (j : ℕ) :
    LocalMatch (adic F P j ℓ ι) τ ℓ (tate (A.data π) j) := by
  rw [← h.finite]
  exact (h.absolute.finite ℓ ι).2 τ hu j

theorem partner_data_unique (h : Tower A F P u a b π) {π' : A.Object}
    (h' : Tower A F P u a b π') :
    A.level π = A.level π' ∧ A.data π = A.data π' := by
  refine ⟨h.level.trans h'.level.symm,?_⟩
  have hz (D : Factors) : tate D 0 = D := by
    simp [tate]
  rw [← hz (A.data π),← hz (A.data π'),← h.finite,← h'.finite]

end
end Level23.LineB.Rank127
