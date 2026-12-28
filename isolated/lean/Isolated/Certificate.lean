import Isolated.Euler
import Isolated.Orthogonal
import Isolated.Bridge
import Mathlib.Tactic.FinCases

/-! # Conditional certification of a proposed family of local parameters

The mean limits below come from the prime-restricted pairing argument in
section 6. These analytic inputs are separated from the algebraic deduction
that the coefficients of the row must be the McKay vector. -/

noncomputable section
namespace Isolated.Certificate
open Filter Polynomial Hermite Orthogonal Euler
open scoped Topology

/-- The diagonal means and two atom masses, along with the pairing limits
against the parity row. Only the matching parity coordinates are measured. -/
structure Data (k e : ℕ) (w : Fin 9 → ℝ) where
  L : ℕ → ℝ[X] →ₗ[ℝ] ℝ
  pos : Rank.Positive L (k+2)
  low : Rank.Moments atTop L 4
  u : ℕ → ℝ
  v : ℕ → ℝ
  hu : Tendsto u atTop (𝓝 (1/5))
  hv : Tendsto v atTop (𝓝 (1/5))
  parity : ∀ i : Fin 9, i.val%2 ≠ e → w i = 0
  limit : Tendsto (fun s => L s (Rank.test e k)) atTop (𝓝 (expand w 2 2))
  cap : expand w 2 2 ≤ ((2*k+e+1 : ℕ):ℝ)
  pair : ∀ i : Fin 9, i.val%2 = e →
    Tendsto (fun s => L s (Q e k * testPoly i)
      + u s * contribution (2*k+e) i phi (1-phi)
      + v s * contribution (2*k+e) i (1-phi) phi) atTop (𝓝 (w i))

variable {k e : ℕ} {w : Fin 9 → ℝ}

theorem identify_row (he : e ≤ 1) (a : Data k e w) :
    w = Orthogonal.coeff (Fusion.v (2*k+e)) := by
  funext i
  by_cases hi : i.val%2 = e
  · exact forced_coeff i hi a.pos a.low a.limit a.cap a.hu a.hv (a.pair i hi)
  rw [a.parity i hi]
  have hp := Fusion.parity (2*k+e)
  rw [show (2*k+e)%2 = e by omega] at hp
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · have hh := hp.1 rfl
    simp only [Nat.add_zero] at hh
    fin_cases i <;> simp [Orthogonal.coeff,hh] at hi ⊢
  · have hh := hp.2 rfl
    fin_cases i <;> simp [Orthogonal.coeff,hh] at hi ⊢

theorem saturation (he : e ≤ 1) (a : Data k e w) :
    expand w 2 2 = ((2*k+e+1 : ℕ):ℝ) := by
  rw [identify_row he a, expand_coeff, Fusion.rank_eq]
  push_cast
  ring

variable {V : Type*} (x z : V → ℝ) (b : V → ℂ) (l r : V → List ℂ)

/-- Row extraction is an analytic input. The residual part of the proposed
lift disappears if the measured constituents use the entire rank. -/
def extraction (k e : ℕ) : Prop :=
  (∀ᶠ u in cofinite, tr (l u) 1 = tr (r u) 1) →
    ∃ w, Nonempty (Data k e w) ∧ (expand w 2 2 = ((2*k+e+1 : ℕ):ℝ) →
      ∀ᶠ u in cofinite, represents (r u) (b u) (fun j => expand w (c (x u) j) (c (z u) j)))

/-- The coefficients are compared at all but finitely many places.
There is no bound here on the number of places tested. -/
theorem certify (he : e ≤ 1) (ha : aligned x z)
    (hb : ∀ᶠ u in cofinite, b u ≠ 0)
    (hl : ∀ᶠ u in cofinite, represents (l u) (b u) (fun j => p (c (x u) j) (2*k+e)))
    (hex : extraction x z b l r k e) :
    (∀ᶠ u in cofinite, ∀ i ≤ count (2*k+e), (poly (l u)).coeff i = (poly (r u)).coeff i) ↔
      ∀ᶠ u in cofinite, poly (l u) = poly (r u) := by
  constructor
  · intro h
    have hc : 1 ≤ count (2*k+e) := by unfold count; split_ifs <;> decide
    obtain ⟨d,⟨a⟩,hs⟩ := hex (by
      filter_upwards [h] with u hu
      exact (prefix_iff _ _ _).mp hu 1 le_rfl hc)
    have hr := hs (saturation he a)
    simp only [identify_row he a, expand_coeff] at hr
    filter_upwards [ha,hb,hl,hr,h] with u hu hbu hlu hru hcu
    exact (candidate_euler _ hu hbu hlu hru).mp hcu
  · intro h
    filter_upwards [h] with u hu i _
    rw [hu]

end Isolated.Certificate
