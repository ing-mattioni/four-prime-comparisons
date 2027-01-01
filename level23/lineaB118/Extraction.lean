module
public import Mathlib

/-!
A conditional extraction for the arithmetic interface of gln.
No external proof or external statement file is imported. In particular,
simplicity of the realised subspace is an explicit hypothesis.
-/
@[expose] public section
open Matrix Complex
namespace Level23.LineB
noncomputable section

section
variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

/-- Simplicity of the actual realised subspace in its ambient cohomology. -/
def SimplePart (act : G → V →ₗ[K] V) (U : Submodule K V) : Prop :=
  U ≠ ⊥ ∧ ∀ W : Submodule K V, W ≤ U →
    (∀ g, ∀ x ∈ W, act g x ∈ W) → W = ⊥ ∨ W = U

/-- Turn simplicity of a subspace into irreducibility of its matrix
representation. The shape of the conclusion agrees with the predicate
in MainClauses.ArithmeticGeometry.IsIrreducible. -/
theorem irreducible_of_part {n : ℕ} {act : G → V →ₗ[K] V} {U : Submodule K V}
    (hs : SimplePart act U) (R : G →* GL (Fin n) K)
    (j : (Fin n → K) →ₗ[K] V) (hj : Function.Injective j) (hr : j.range = U)
    (he : ∀ g x, j ((R g).val *ᵥ x) = act g (j x)) :
    0 < n ∧ ∀ W : Submodule K (Fin n → K),
      (∀ g, ∀ x ∈ W, (R g).val *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤ := by
  subst U
  constructor
  · by_contra! h
    obtain rfl : n = 0 := by omega
    apply hs.1
    rw [LinearMap.range_eq_bot]
    apply LinearMap.ext
    intro x
    exact (congrArg j (Subsingleton.elim x 0)).trans (map_zero j)
  · intro W hw
    have hsub : W.map j ≤ j.range := by
      rintro _ ⟨x,_,rfl⟩
      exact ⟨_,rfl⟩
    have hstab : ∀ g, ∀ y ∈ W.map j, act g y ∈ W.map j := by
      rintro g _ ⟨x,hx,rfl⟩
      exact ⟨_,hw g x hx,he g x⟩
    have hi := Submodule.map_injective_of_injective hj
    rcases hs.2 _ hsub hstab with h|h
    · exact .inl (hi (h.trans (Submodule.map_bot j).symm))
    exact .inr (hi (h.trans (Submodule.map_top j).symm))

end

section
variable {C P : Type*}

/-- Descend from an isobaric multiset to one unitary cuspidal constituent
of the same rank, using the normalized twist. -/
theorem singleton_twist {A : Multiset C} {n : ℕ} (rk : C → ℕ)
    (twist : C → C) (unitary : C → Prop)
    (ht : ∀ π, rk (twist π) = rk π)
    (hr : (A.map rk).sum = n) (hu : ∀ π ∈ A.map twist, unitary π)
    (hc : A.card = 1) :
    ∃ π, A.map twist = {π} ∧ unitary π ∧ rk π = n := by
  obtain ⟨π,rfl⟩ := Multiset.card_eq_one.mp hc
  refine ⟨twist π, by simp, hu _ (by simp), ?_⟩
  rw [ht]
  simpa using hr

/-- Recover the inverse archimedean factor and every finite inverse factor.
The parameter t is a complex shift, eventually the cohomological weight
divided by two. `complete` can be instantiated by the external predicate
`LocalLanglandsTheory.Completes` with its remaining arguments fixed. -/
theorem shifted_factors
    {t : ℂ} {finite model : P → ℂ → ℂ} {gamma inverseArch : ℂ → ℂ}
    {μ : Multiset ℂ}
    {complete : (P → ℂ → ℂ) → Multiset ℂ → Prop}
    (hfinite : ∀ v z, model v z = finite v (z + t))
    (hgamma : ∀ z, (μ.map fun x => Gammaℝ (z + x)).prod = gamma (z + t))
    (hcomplete : complete (fun v z => finite v (z + t)) μ)
    (harch : ∀ ν, complete model ν →
      ∀ z, (ν.map fun x => (Gammaℝ (z + x))⁻¹).prod = inverseArch z) :
    complete model μ ∧ ∀ s, (∀ v, finite v s = model v (s - t)) ∧
      (gamma s)⁻¹ = inverseArch (s - t) := by
  have hh : complete model μ := by
    rwa [show model = (fun v z => finite v (z + t)) from funext₂ hfinite]
  refine ⟨hh,fun s => ⟨fun v => ?_,?_⟩⟩
  · rw [hfinite,sub_add_cancel]
  rw [← harch μ hh,Multiset.prod_map_inv,hgamma,sub_add_cancel]

/-- The polar factors removed in an entire completion at unitary scale.
This computation includes the trivial degree-one constituent. -/
theorem polar_replicate (m : ℕ) (s : ℂ) :
    ((Multiset.replicate m (0 : ℝ)).map fun τ : ℝ =>
      (s - τ * I) * (s - 1 - τ * I)).prod = (s * (s - 1)) ^ m := by
  simp [Multiset.map_replicate,Multiset.prod_replicate]

end

section
variable {K V G C P : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

/-- The polar factors belong to the entire numerator. The predicate is
specialized to inverse Euler factors, including at the bad places. -/
def Completed (D : P → ℂ → ℂ) (μ : Multiset ℂ) (T : Multiset ℝ)
    (N : ℝ) (η : ℂ) (Λ : ℂ → ℂ) : Prop :=
  (∀ x ∈ μ, 0 ≤ x.re) ∧ 0 < N ∧ ‖η‖ = 1 ∧ Differentiable ℂ Λ ∧
  (∀ s, Λ s = η * (starRingEnd ℂ) (Λ (1 - (starRingEnd ℂ) s))) ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun v => (D v s)⁻¹)
    (Λ s * (μ.map fun x => (Gammaℝ (s + x))⁻¹).prod /
      ((N : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod))

/-- Logical and analytic consequences of the weight-part data. The carrier
C indexes cuspidal representations. P indexes finite places. The premises
correspond to explicit, separately identified fields of the gln interface.
No theorem supplying those data for a general motive is assumed globally. -/
theorem reciprocity_of_data
    {act : G → V →ₗ[K] V} {U : Submodule K V} (hs : SimplePart act U)
    {n : ℕ} (R : G →* GL (Fin n) K)
    (j : (Fin n → K) →ₗ[K] V) (hj : Function.Injective j) (hr : j.range = U)
    (he : ∀ g x, j ((R g).val *ᵥ x) = act g (j x))
    (rk : C → ℕ) (twist : C → C) (unitary : C → Prop)
    (linv : Multiset C → P → ℂ → ℂ) (arch : Multiset C → ℂ → ℂ)
    (poles : Multiset C → Multiset ℝ) (shifts : Multiset C → Multiset ℂ)
    (A : Multiset C) (w : ℤ)
    (hc : A.card = 1 ↔ (0 < n ∧ ∀ W : Submodule K (Fin n → K),
      (∀ g, ∀ x ∈ W, (R g).val *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤))
    (ht : ∀ π, rk (twist π) = rk π)
    (hrk : (A.map rk).sum = n) (hu : ∀ π ∈ A.map twist, unitary π)
    (D : P → ℂ → ℂ) (gamma : ℂ → ℂ)
    (hfin : D = linv A)
    (hshift : ∀ v z, linv (A.map twist) v z = linv A v (z + w / 2))
    (t : ℕ) (N : ℝ) (η : ℂ) (Λ L : ℂ → ℂ)
    (hpole : Multiset.replicate t 0 = poles (A.map twist))
    (hL : ∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re →
      HasProd (fun v => (D v s)⁻¹) (L s / (s - w / 2 - 1) ^ t))
    (hΛ : ∃ μ : Multiset ℂ, (∀ z, (μ.map fun x => Gammaℝ (z + x)).prod = gamma (z + w / 2)) ∧
      Completed (fun v z => D v (z + w / 2)) μ (Multiset.replicate t 0) N η (fun z => Λ (z + w / 2)))
    (harch : ∀ z, ((shifts (A.map twist)).map fun x => (Gammaℝ (z + x))⁻¹).prod =
      arch (A.map twist) z)
    (hunique : ∀ μ, Completed (linv (A.map twist)) μ (Multiset.replicate t 0)
      N η (fun z => Λ (z + w / 2)) → μ = shifts (A.map twist)) :
    ∃ π, A.map twist = {π} ∧ unitary π ∧ rk π = n ∧
      poles {π} = Multiset.replicate t 0 ∧
      (∀ s, (∀ v, D v s = linv {π} v (s - w / 2)) ∧
        (gamma s)⁻¹ = arch {π} (s - w / 2)) ∧
      (∀ z : ℂ, 1 < z.re → HasProd (fun v => (linv {π} v z)⁻¹)
        (L (z + w / 2) / (z - 1) ^ t)) ∧
      Completed (linv {π}) (shifts {π}) (poles {π}) N η (fun z => Λ (z + w / 2)) := by
  obtain ⟨π,hπ,huπ,hrπ⟩ := singleton_twist rk twist unitary ht hrk hu
    (hc.mpr (irreducible_of_part hs R j hj hr he))
  obtain ⟨μ,hm,hcomp⟩ := hΛ
  have hf (v z) : linv (A.map twist) v z = D v (z + w / 2) := by rw [hfin,hshift]
  obtain ⟨hc',hall⟩ := shifted_factors
    (complete := fun d a => Completed d a (Multiset.replicate t 0) N η
      (fun z => Λ (z + w / 2))) (inverseArch := arch (A.map twist)) hf hm hcomp
    (fun ν hv => by rw [hunique ν hv]; exact harch)
  refine ⟨π,hπ,huπ,hrπ,?_⟩
  rw [← hπ,← hpole,← hunique μ hc']
  refine ⟨rfl,hall,fun z hz => ?_,hc'⟩
  have hl := hL (z + w / 2) (by simp only [add_re,div_ofNat_re,intCast_re]; linarith)
  simp only [hf,add_sub_cancel_right] at hl ⊢
  exact hl

end
end
end Level23.LineB
