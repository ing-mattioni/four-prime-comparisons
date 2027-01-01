import ClassTransfer
import HeckeStrip
import Level23.IdelicProduct
import Level23.IdelicTransport
import Level23.AdelicEigen
import Level23.AdelicCuspidal

/-! Unconditional reciprocity and the two inducing lines at level 23. -/
open NumberField Representation Level23.Monomial
open scoped Classical
noncomputable section

namespace Level23.Inductor

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (E : IntermediateField ℚ L) (χ : E.fixingSubgroup →* ℂ)

/-- The archimedean part of reciprocity. -/
theorem arch (g : A) (hg : HA34.OAI.NumberTheory.Transcendence.Arith.archConj g ∈ subgroup E) :
    (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.parity (realized E χ) (InfinitePlace.mk (HA34.OAI.NumberTheory.Transcendence.Arith.archEmb (base E) g)) : ℂ) =
      χ (restrict E ⟨_,hg⟩) := by
  refine @HA34.OAI.NumberTheory.Transcendence.Arith.CFT.ReciprocityAt.rec (base E) _ (motive := fun _ => ?_)
    ?_ (@HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity.atField reciprocity (base E) _)
  intro _ _ _ _ ha
  exact congrArg B.val (ha (corresponds E χ) g hg)

def NativeValues (c : ClassGroup (𝓞 E) →* ℂ) : Prop :=
  ∀ (U : Idelic.Place E) (π : (U.adicCompletion E)ˣ),
    Valued.v π.val = WithZero.exp (-1 : ℤ) →
    ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.LiesOver U.asIdeal →
      ∀ σ : Gal(L/E), IsArithFrobAt (𝓞 E) σ Q →
      Idelic.classCharacter E c (IdeleClassGroup.ofAdicCompletion (𝓞 E) E U π) =
        χ (E.fixingSubgroupEquiv.symm σ)

theorem native_lift [IsTotallyComplex E] (hu : Unramified E χ) :
    ∃ c : ClassGroup (𝓞 E) →* ℂ, Idelic.Strip c ∧
      Idelic.Unramified E (Idelic.classCharacter E c) ∧ NativeValues E χ c := by
  obtain ⟨c,hc⟩ := unramified_reciprocity E χ hu
  refine ⟨c, Idelic.hecke_strip c, Idelic.unramified E c, ?_⟩
  intro U π hπ Q hQ ho σ hs
  rw [Idelic.classCharacter_uniformizer E c U π hπ]
  exact hc U Q hQ ho σ hs

open Artin.CubicFamily in
theorem cubic_family (m : Parameter) :
    ∃ ψ : (Artin.CubicFamily.E m).fixingSubgroup →* ℂ, orderOf ψ = 3 ∧
      Nonempty ((ind (Artin.CubicFamily.E m).fixingSubgroup.subtype (line ψ)).Equiv (rep m)) ∧
      ∃ c : ClassGroup (𝓞 (Artin.CubicFamily.E m)) →* ℂ, Idelic.Strip c ∧
        Idelic.Unramified _ (Idelic.classCharacter _ c) ∧ NativeValues _ ψ c := by
  let _ := imaginary m
  obtain ⟨ψ,hord,hind⟩ := induced m
  exact ⟨ψ,hord,hind,native_lift _ ψ (family_unramified m ψ)⟩

namespace Kummer
local instance (K : Type) [Field K] [NumberField K] (v : HA34.OAI.NumberTheory.Transcendence.Arith.Place K) :
    NormedField (HA34.OAI.NumberTheory.Transcendence.Arith.Place.Completion v) := HA34.OAI.NumberTheory.Transcendence.Arith.Place.instNormedFieldCompletion v
local instance (K : Type) [Field K] [NumberField K] :
    CommGroup (HA34.OAI.NumberTheory.Transcendence.Arith.Idele K) := by unfold HA34.OAI.NumberTheory.Transcendence.Arith.Idele; infer_instance
local instance (K : Type) [Field K] [NumberField K] :
    TopologicalSpace (HA34.OAI.NumberTheory.Transcendence.Arith.Idele K) := by unfold HA34.OAI.NumberTheory.Transcendence.Arith.Idele; infer_instance
local instance (K : Type) [Field K] [NumberField K] :
    IsTopologicalGroup (HA34.OAI.NumberTheory.Transcendence.Arith.Idele K) := by
  let _ : Fact (∀ v : HA34.OAI.NumberTheory.Transcendence.Arith.Place K, IsOpen (HA34.OAI.NumberTheory.Transcendence.Arith.Place.subgroup v : Set (HA34.OAI.NumberTheory.Transcendence.Arith.Place.Completion v)ˣ)) :=
    ⟨fun v => HA34.OAI.NumberTheory.Transcendence.Arith.Place.isOpen_subgroup v⟩
  unfold HA34.OAI.NumberTheory.Transcendence.Arith.Idele
  infer_instance


open KummerFamily in
theorem kummer_order (p : ℕ) [Fact p.Prime] :
    orderOf (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toMonoidHom (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.toChar (realized (cyclo p) (chi p)))) = p :=
  (order_realized (cyclo p) (chi p)).trans (order_chi p)

end Kummer
end Level23.Inductor

namespace Level23.Artin.CubicInduction
open Polynomial

theorem local_oriented (U : FinitePlaceD) (π : (U.adicCompletion D)ˣ)
    (hπ : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Q.LiesOver U.asIdeal] {σ : Gal(K/D)}
    (hσ : IsArithFrobAt (𝓞 D) σ Q) :
    orientedHecke (IdeleClassGroup.ofAdicCompletion (𝓞 D) D U π) = chi (galH σ) :=
  local_oriented_of_reciprocity Inductor.oriented_reciprocity U π hπ Q hσ

theorem local_opposite (U : FinitePlaceD) (π : (U.adicCompletion D)ˣ)
    (hπ : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Q.LiesOver U.asIdeal] {σ : Gal(K/D)}
    (hσ : IsArithFrobAt (𝓞 D) σ Q) :
    (orientedHecke ^ 2) (IdeleClassGroup.ofAdicCompletion (𝓞 D) D U π) =
      (chi ^ 2) (galH σ) := by
  change (orientedHecke _) ^ 2 = (chi _) ^ 2
  rw [local_oriented U π hπ Q hσ]

theorem oriented_unique (ξ : Idelic.C D →ₜ* ℂ) (hξ : Idelic.Unramified D ξ) :
    ξ = orientedHecke ↔ ∀ U, frobValue ξ U = chi (relativeFrob U) :=
  oriented_unique_of_reciprocity Inductor.oriented_reciprocity ξ hξ

theorem arithmetic_correspondence :
    orderOf orientedHecke = 3 ∧
    (∀ U, frobValue orientedHecke U = chi (relativeFrob U)) ∧
    Nonempty ((ind Habs.subtype (line chiAbs)).Equiv absoluteRho) ∧
    Nonempty ((ind Habs.subtype (line (chiAbs ^ 2))).Equiv absoluteRho) ∧
    (∀ p : Nat.Primes, (∏ U ∈ above p,
      (1 - C (frobValue orientedHecke U) * X ^ U.asIdeal.inertiaDeg ℤ)) =
        (etaEuler p.val).map (Int.castRingHom ℂ)) ∧
    Differentiable ℂ etaL ∧ IsHeckeProduct orientedHecke etaL ∧
    IsHeckeProduct (orientedHecke ^ 2) etaL := by
  obtain ⟨hpol,he,hp,_⟩ := hecke_comparison orientedHecke_unramified orientedHecke_nontrivial
  exact ⟨orientedHecke_order,(oriented_unique _ orientedHecke_unramified).mp rfl,
    ⟨absoluteInduced⟩,⟨absoluteInducedOpposite⟩,hpol,he,hp,fun _ hs => (oriented_products hs).2⟩

end Level23.Artin.CubicInduction
end
