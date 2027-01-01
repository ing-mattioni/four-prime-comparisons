module
public import Level23.Rec130Moments
public import Level23.Rec130Shift

/-! Local Euler data with finite-dimensional operators. Traces in positive
degree are independent of the model, even if its dimension changes. -/
@[expose] public section
open Level23.Reciprocity Polynomial Module NumberField
namespace Level23.LineB.Baez
noncomputable section

structure Fibre (d : ℕ) (D : ℂ[X]) where
  size : ℕ
  bound : size ≤ d
  op : Matrix (Fin size) (Fin size) ℂ
  determinant : D = op.charpolyRev

variable {d e : ℕ} {D E : ℂ[X]}

namespace Fibre

def moment (U : Fibre d D) (i : ℕ) := (U.op ^ i).trace

theorem independent (U : Fibre d D) (V : Fibre e D) {i : ℕ} (hi : 0 < i) :
    U.moment i = V.moment i :=
  Moments.converse U.op V.op (U.determinant.symm.trans V.determinant) i hi

theorem criterion (U : Fibre d D) (V : Fibre e E) (c : ℂ) (he : e ≤ d) :
    D = E.comp (C c * X) ↔
      ∀ i : ℕ, 0 < i → i ≤ d → U.moment i = c^i * V.moment i := by
  have h := Moments.scaled U.op V.op c (d := d)
    (by simpa only [Fintype.card_fin] using U.bound)
    (by simpa only [Fintype.card_fin] using V.bound.trans he)
  rw [← U.determinant,← V.determinant] at h
  exact h

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (T : Module.End K V) (σ : K →+* ℂ) (hd : finrank K V ≤ d) (he : D = T.charpoly.reverse.map σ)

def ofEnd : Fibre d D where
  size := finrank K V
  bound := hd
  op := σ.mapMatrix (LinearMap.toMatrix (finBasis K V) (finBasis K V) T)
  determinant := by
    rw [Local.charpoly_change,← Matrix.reverse_charpoly,LinearMap.charpoly_toMatrix,he]

theorem ofEnd_trace (i : ℕ) :
    (ofEnd T σ hd he).moment i = σ (LinearMap.trace K V (T^i)) := by
  change (σ.mapMatrix (LinearMap.toMatrix (finBasis K V) (finBasis K V) T) ^ i).trace = _
  rw [← map_pow,RingHom.mapMatrix_apply,← AddMonoidHom.map_trace,
    LinearMap.trace_eq_matrix_trace _ (finBasis K V),← LinearMap.toMatrix_pow]

variable (R : Representation K Artin.Absolute V) (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    (g : Artin.Absolute)
    (hs : ∀ x ∈ Local.inv R (Q.inertia Artin.Absolute),
      R g x ∈ Local.inv R (Q.inertia Artin.Absolute))

/-- The arithmetic side may be formed before embedding in ℂ, on actual
inertia invariants, including at a ramified place. -/
def inertia (h : finrank K V ≤ d)
    (a : D = (Local.factor R (Q.inertia _) g hs).map σ) : Fibre d D :=
  ofEnd ((R g).restrict hs) σ (Submodule.finrank_le _ |>.trans h) a

theorem inertia_trace (h : finrank K V ≤ d)
    (a : D = (Local.factor R (Q.inertia _) g hs).map σ) (i : ℕ) :
    (inertia σ R Q g hs h a).moment i =
      σ (LinearMap.trace K _ (((R g).restrict hs)^i)) :=
  ofEnd_trace _ σ _ _ i

end Fibre

abbrev Fibres (d : ℕ) (B : Factors) := ∀ p, Fibre d (B.poly p)

end
end Level23.LineB.Baez
