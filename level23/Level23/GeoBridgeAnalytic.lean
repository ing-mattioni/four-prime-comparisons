module
public import Level23.GeoBridgeGeometry
public import Level23.GeoBridgeMatrix

/-! Conditional automorphic extraction for any absolutely primitive Artin
piece. Its geometric and matrix hypotheses have been proved above.
The isobaric automorphy and analytic inputs remain explicit hypotheses.
The integer w records the analytic shift, and is zero for H⁰. -/
@[expose] public section
open Matrix Complex
namespace Level23.LineB.Corner
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ

variable {G X K C S : Type*} [Group G] [Field K] [CharZero K]
  [Fintype X] [DecidableEq X] {σ : G →* Equiv.Perm X}
  (E : IntermediateField ℚ Qbar) (P : Piece σ E)
  (hP : (P.extend (algebraMap E Qbar)).Simple) (i : E →+* K)

include hP

theorem single_constituent (rk : C → ℕ) (twist : C → C) (unitary : C → Prop)
    (A : Multiset C)
    (hc : 0 < (P.extend i).degree → (∀ W : Submodule K (Fin (P.extend i).degree → K),
      (∀ g, ∀ x ∈ W, ((P.extend i).matrix g).val *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) → A.card = 1)
    (ht : ∀ π, rk (twist π) = rk π)
    (hrk : (A.map rk).sum = P.degree) (hu : ∀ π ∈ A.map twist, unitary π) :
    ∃ π, A.map twist = {π} ∧ unitary π ∧ rk π = P.degree := by
  obtain ⟨hn,hs⟩ := (P.extend i).matrix_simple (P.absolute E hP i)
  exact singleton_twist rk twist unitary ht hrk hu (hc hn hs)

theorem reciprocity_from_isobaric
    (rk : C → ℕ) (twist : C → C) (unitary : C → Prop)
    (linv : Multiset C → S → ℂ → ℂ) (arch : Multiset C → ℂ → ℂ)
    (poles : Multiset C → Multiset ℝ) (shifts : Multiset C → Multiset ℂ)
    (A : Multiset C) (w : ℤ)
    (hc : 0 < (P.extend i).degree → (∀ W : Submodule K (Fin (P.extend i).degree → K),
      (∀ g, ∀ x ∈ W, ((P.extend i).matrix g).val *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) → A.card = 1)
    (ht : ∀ π, rk (twist π) = rk π)
    (hrk : (A.map rk).sum = P.degree) (hu : ∀ π ∈ A.map twist, unitary π)
    (D : S → ℂ → ℂ) (gamma : ℂ → ℂ)
    (hfin : D = linv A)
    (hshift : ∀ v z, linv (A.map twist) v z = linv A v (z + w / 2))
    (t : ℕ) (N : ℝ) (η : ℂ) (Λ L : ℂ → ℂ)
    (hpole : Multiset.replicate t 0 = poles (A.map twist))
    (entire : Differentiable ℂ L)
    (hL : ∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re →
      HasProd (fun v => (D v s)⁻¹) (L s / (s - w / 2 - 1) ^ t))
    (hΛ : ∃ μ : Multiset ℂ, (∀ z, (μ.map fun x => Gammaℝ (z + x)).prod = gamma (z + w / 2)) ∧
      Completed (fun v z => D v (z + w / 2)) μ (Multiset.replicate t 0) N η (fun z => Λ (z + w / 2)))
    (harch : ∀ z, ((shifts (A.map twist)).map fun x => (Gammaℝ (z + x))⁻¹).prod =
      arch (A.map twist) z)
    (hunique : ∀ μ, Completed (linv (A.map twist)) μ (Multiset.replicate t 0)
      N η (fun z => Λ (z + w / 2)) → μ = shifts (A.map twist)) :
    ∃ π, A.map twist = {π} ∧ unitary π ∧ rk π = P.degree ∧
      poles {π} = Multiset.replicate t 0 ∧
      (∀ s, (∀ v, D v s = linv {π} v (s - w / 2)) ∧
        (gamma s)⁻¹ = arch {π} (s - w / 2)) ∧
      (∃ g H, UnitaryL (linv {π}) (shifts {π}) N g H) ∧
      ∀ g H, UnitaryL (linv {π}) (shifts {π}) N g H → ExactShift w t L Λ g H := by
  have hs := (P.extend i).part_iff.mpr (P.absolute E hP i)
  have he := (P.extend i).matrix_simple (P.absolute E hP i)
  have he' : P.degree = (P.extend i).degree := (P.rank_extend i).symm
  obtain ⟨π,hπ,huπ,hrπ,hp,ha,hord,hnum⟩ :=
    reciprocity_of_data hs (P.extend i).matrix (P.extend i).embed (P.extend i).injective
      (P.extend i).range (P.extend i).matrix_equivariant rk twist unitary linv arch poles shifts A w
      ⟨fun _ => he,fun h => hc h.1 h.2⟩ ht (hrk.trans he') hu D gamma hfin hshift t N η Λ L
      hpole hL hΛ harch hunique
  rw [hp] at hnum
  exact ⟨π,hπ,huπ,hrπ.trans he'.symm,hp,ha,from_entire_numerators w entire hord hnum⟩

end
end Level23.LineB.Corner
