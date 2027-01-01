module
public import Level23.Rec130Fibre
public import Level23.Rank127Input

/-! Conditional extraction from a sum with multiplicities. The input
places one cuspidal on each step of a strictly increasing filtration.
The length-one criterion and the global comparison are conclusions. -/
@[expose] public section
open Level23.Reciprocity Module
namespace Level23.LineB.Baez
noncomputable section
open Rank127

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V}

structure Filtration (ρ : Representation k G V) (r : ℕ) where
  step : Fin (r+1) → Subrepresentation ρ
  strict : StrictMono step
  first : step 0 = ⊥
  last : step (Fin.last r) = ⊤

theorem Filtration.one {r : ℕ} (f : Filtration ρ r) (hs : ρ.IsIrreducible) : r = 1 := by
  let : IsSimpleOrder (Subrepresentation ρ) := hs
  have hn : r ≠ 0 := by
    intro h
    have e : (0 : Fin (r+1)) = Fin.last r := by apply Fin.ext; simp [h]
    exact bot_ne_top (f.first.symm.trans ((congrArg f.step e).trans f.last))
  by_contra he
  let i : Fin (r+1) := ⟨1,by omega⟩
  have ha := f.strict (show 0 < i by change 0 < (1:ℕ); decide)
  have hb := f.strict (show i < Fin.last r by change 1 < r; omega)
  rw [f.first] at ha
  rw [f.last] at hb
  exact (eq_bot_or_eq_top (f.step i)).elim ha.ne' hb.ne



/-- Analytic, arithmetic and automorphic inputs are separate. At a local
place missing eigenvalues may reduce the size of either matrix.
No moment above the ambient rank is part of the assumptions. -/
structure Match (A : Catalogue) (ρ : Representation k G V) (w : ℤ)
    (B : Factors) (r : ℕ) where
  finite : FiniteDimensional k V
  filtration : Filtration ρ r
  labels : Fin r → A.Object
  cusp : ∀ i, A.unitaryCusp (labels i)
  dimension : ∑ i, A.rank (labels i) = finrank k V
  motive : Fibres (finrank k V) B
  standard : ∀ i, Fibres (A.rank (labels i)) (A.data (labels i))
  trace : ∀ (p : Nat.Primes) (n : ℕ), 0 < n → n ≤ finrank k V →
    (motive p).moment n = radius w p ^ n * ∑ i, (standard i p).moment n
  infinity : ∀ s, B.scale s = ∏ i, (A.data (labels i)).scale (s - center w)

variable {A : Catalogue} {w : ℤ} {B : Factors} {r : ℕ}

def Answer (A : Catalogue) (w : ℤ) (d : ℕ) (B : Factors) (π : A.Object) : Prop :=
  ∃ h : A.unitaryCusp π, A.rank π = d ∧ B = shift w (A.data π) ∧
    Compared w B (A.data π) (A.valid π h)

theorem extract (m : Match A ρ w B r) (hs : ρ.IsIrreducible) :
    r = 1 ∧ ∃! π, π ∈ Set.range m.labels ∧ Answer A w (finrank k V) B π := by
  have hr := m.filtration.one hs
  subst r
  have hdim := m.dimension
  rw [Fintype.sum_unique] at hdim
  have hf (p : Nat.Primes) :
      B.poly p = (shift w (A.data (m.labels default))).poly p := by
    apply ((m.motive p).criterion (m.standard default p) (radius w p) hdim.le).mpr
    intro i hi he
    simpa only [Fintype.sum_unique] using m.trace p i hi he
  have ha : B.scale = (shift w (A.data (m.labels default))).scale := by
    funext s
    simpa only [Fintype.prod_unique,shift] using m.infinity s
  have eq : B = shift w (A.data (m.labels default)) := by
    exact congrArg₂ Factors.mk (funext hf) ha
  refine ⟨rfl,m.labels default,⟨⟨_,rfl⟩,m.cusp default,hdim,eq,analytic _ eq⟩,?_⟩
  rintro _ ⟨⟨i,rfl⟩,_⟩
  exact congrArg m.labels (Subsingleton.elim _ _)

end
end Level23.LineB.Baez
