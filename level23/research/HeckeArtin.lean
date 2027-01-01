import Level23.RationalTransfer
import Level23.ConductorOdd
import Level23.KummerFamily
import HAProof

/-!
The analytic proof terms originate in openai/math, family 384.
ReplayHA loads the checked dependencies of the two MIT HeckeArtin targets.
Here we eliminate the exported structures into our independently stated
local and analytic conditions, then compute the determinants in coset coordinates.
-/

open NumberField
open scoped Classical
namespace Level23.Transfer

variable {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [IsGalois K F] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem artin [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(F/K) V) : Analytic ρ := by
  obtain ⟨D,hD,hL⟩ :=
    HA34.OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction K F V ρ
  refine ⟨D,?_,?_⟩
  · exact HA34.OAI.NumberTheory.ExtendedRiemannHypothesis.HasArtinEulerFactors.rec
      (motive := fun _ => LocalData ρ D) (fun a b c => ⟨a,b,c⟩) hD
  · intro S
    obtain ⟨L,he,hr⟩ := hL S
    refine ⟨L,?_⟩
    refine HA34.OAI.NumberTheory.ExtendedRiemannHypothesis.IsLFunction.rec
      (motive := fun _ => ?_) ?_ he
    exact fun a b c => ⟨a,b,c,hr⟩

theorem monomial {ι : Type} [Fintype ι] {H : Subgroup Gal(F/K)}
    (C : Monomial.Chart H ι) (χ : H →* ℂ) : Explicit C χ :=
  explicit_of_analytic C χ (artin _)

open Artin.CubicFamily in
theorem infinite_artin :
    ∃ f : ℕ → Parameter, (∀ i j, i ≠ j → ¬ Nonempty (E (f i) ≃ₐ[ℚ] E (f j)) ∧
       ¬ Nonempty (L (f i) ≃ₐ[ℚ] L (f j))) ∧
      ∀ i, OddInduced (f i) ∧ Analytic (rep (f i)) := by
  obtain ⟨f,hn,hi⟩ := infinitely_many
  exact ⟨f,hn,fun i => ⟨hi i,artin _⟩⟩


open Artin Artin.CubicFamily in
theorem unbounded_conductor (B : ℕ) :
    ∃ (m : Parameter) (N : ℕ), OddInduced m ∧ IsArtinConductor (rep m) N ∧
      B < N ∧ Analytic (rep m) := by
  obtain ⟨m,N,h,hc,hB⟩ := unbounded_conductors B
  exact ⟨m,N,h,hc,hB,artin _⟩

open KummerFamily in
theorem kummer (p : ℕ) [Fact p.Prime] :
    Module.finrank ℂ (Axis p → ℂ) = p-1 ∧ orderOf (chi p) = p ∧
    (rho p).IsIrreducible ∧ Analytic (rho p) ∧ Explicit (chart p) (chi p) :=
  ⟨rank p,order_chi p,irreducible p,artin _,monomial _ _⟩

open KummerFamily in
theorem unbounded_rank (B : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), B < Module.finrank ℂ (Axis p → ℂ) ∧
      (rho p).IsIrreducible ∧ Analytic (rho p) ∧ Explicit (chart p) (chi p) := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (B + 2)
  let : Fact p.Prime := ⟨hprime⟩
  exact ⟨p, inferInstance, by rw [rank]; omega, (kummer p).2.2⟩

open Artin Artin.CubicFamily in
theorem cubic_euler (m : Parameter) {a D : ℤ} (he : a ^ 2 * D = Δ m) (hs : Squarefree D) :
    OddInduced m ∧ IsArtinConductor (rep m) D.natAbs ∧
      PolynomialL (fun p => @explicitEuler m D p.val ⟨p.property⟩) :=
  ⟨oddInduced m, conductor_factor m he hs, explicit_product m he hs (artin _)⟩

open Artin.CubicFamily in
theorem cubic_squarefree (m : Parameter) (hs : Squarefree (Δ m)) :
    PolynomialL (fun p => @rootsDenominator m p.val ⟨p.property⟩) :=
  squarefree_product m hs (artin _)

end Level23.Transfer

#print axioms HA34.OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction
#print axioms HA34.OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction
#print axioms Level23.Transfer.artin
#print axioms Level23.Transfer.monomial
#print axioms Level23.Transfer.infinite_artin
#print axioms Level23.Transfer.unbounded_conductor
#print axioms Level23.Transfer.kummer
#print axioms Level23.Transfer.unbounded_rank
#print axioms Level23.Transfer.cubic_euler
#print axioms Level23.Transfer.cubic_squarefree
