module
public import Level23.UnitaryCyclic
public import Level23.UnitaryStrong
public import Level23.AutomorphicInfinite
public import Level23.AdelicOmega

/-!
The inducing vector is a genuine Hilbert-space Hecke eigenvector at all
primes, has weight one and the prescribed central character. These relations
pass to every commuting projection without loss at the bad prime.
-/
@[expose] public section
open UpperHalfPlane NumberField OMA.Mo131814
open scoped Classical MonoidAlgebra
namespace Level23.Adelic.Automorphic.Form
noncomputable section
variable (B : Form)

/-- Unitary central character on every vector of the completion. -/
theorem center (u : Aˣ) (x : B.H) :
    B.π (scalar2 u) x = omega (QuotientGroup.mk u) • x := by
  refine B.dense.induction_on x (isClosed_eq (B.π _).continuous
    (continuous_const_smul _ : Continuous (fun x : B.H => omega (QuotientGroup.mk u) • x))) ?_
  intro f
  rw [π_embed,central_character,map_smul]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem infinite_dimensional : ¬FiniteDimensional ℂ B.H := by
  intro hd
  have : FiniteDimensional ℂ space := FiniteDimensional.of_injective B.embed B.injective
  exact Automorphic.infinite (FiniteDimensional.of_surjective project.toLinearMap surjective)

/-- The simultaneous level, weight and Hecke equations. -/
structure NewLine (v : B.H) : Prop where
  level : ∀ (k : G A), arch k = 1 → finitePart k ∈ K1 → B.π k v = v
  weight : ∀ k : G ℝ, 0 < k.det.val → k • I = I →
    B.π (join k 1) v = ((Real.sqrt k.det.val : ℂ) / denom k I) • v
  eigen : ∀ p : ℕ, ∀ hp : p.Prime,
    ∑ i : HeckeIndices p, B.π (Orbit.fixedShift p hp i) v =
      ((Real.sqrt p : ℂ) * ((@rootCount p ⟨hp⟩ : ℂ) - 1)) • v

theorem vector_spec : B.NewLine B.vector := by
  constructor
  · intro k ha hf
    rw [π_vector,fixed k ha hf,vector]
  · intro k hp hk
    rw [π_vector,weight_one k hp hk,map_smul,vector]
  · intro p hp
    simp_rw [π_vector]
    rw [← map_sum,hecke,map_smul,vector]

theorem projected_spec (T : B.H →L[ℂ] B.H) (ht : B.Commutes T) :
    B.NewLine (T B.vector) := by
  constructor
  · intro k ha hf
    rw [← ht,B.vector_spec.level k ha hf]
  · intro k hp hk
    rw [← ht,B.vector_spec.weight k hp hk,map_smul]
  · intro p hp
    simp_rw [← ht _ B.vector]
    rw [← map_sum,B.vector_spec.eigen p hp,map_smul]

theorem irreducible_of_unique_line
    (hs : ∀ v, B.NewLine v → ∃ a : ℂ, v = a • B.vector) : B.Irreducible :=
  B.irreducible_of_commutant (fun T ht => hs _ (B.projected_spec T ht))

end
end Level23.Adelic.Automorphic.Form
