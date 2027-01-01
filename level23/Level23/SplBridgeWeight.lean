module
public import Level23.SplBridgeCriterion
public import Level23.GeoAllPlaces

/-! Conditional automorphy from a pointwise isobaric comparison. The
cardinality and rank in the conclusion are both derived, including
when the proposed multiset has repeated terms. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.LineB.Weight
noncomputable section
open Corner Character
attribute [local instance] Place.prime

variable {F B : Fld} [NumberField F] [NumberField B] {X : Type}
  [Fintype X] [DecidableEq X] {σ : Gal(Qb/F) →* Equiv.Perm X}
  (P : Piece σ B) [Forms] [Data]
open Data

/-- Only the arithmetic and analytic data remain. In particular there is
no clause asserting the number of summands, total degree, irreducibility,
or a logical equivalence involving cuspidality. -/
structure Isobaric (τ : B →+* ℂ) (A : Multiset (CF F)) (D : LocalFactors F) (t : ℕ) : Prop where
  analytic : IsLFunction 0 A D t
  parts : ∀ v : Place B,
    ∀ (i : PadicAlgCl v.ℓ ≃+* ℂ) R,
      (∀ a, i (v.j a) = τ a) → (ofPiece P).IsPart v 0 (n := P.degree) R →
        IsSerreFactors i R D 0 ∧
        ∀ N η Λ, IsCompleted D 0 (Multiset.replicate t 0) N η Λ → HasArtinConductor i R N
  unitary : IsUnitary (twist A 0)
  shift : ∀ p z, localLFactorInv (twist A 0) p z = localLFactorInv A p z
  pole : ∀ N η Λ, IsCompleted D 0 (Multiset.replicate t 0) N η Λ →
    Multiset.replicate t 0 = poles (twist A 0)
  arch : ∀ s, ((shifts (twist A 0)).map fun x => (Complex.Gammaℝ (s + x))⁻¹).prod =
    inverseArchimedeanLFactor (twist A 0) s
  uniqueness : ∀ μ T N η Λ, Completed (localLFactorInv (twist A 0)) μ T N η Λ →
    μ = shifts (twist A 0)

variable (hP : (P.extend (algebraMap B Qb)).Simple) (τ : B →+* ℂ)
include hP

theorem of_singleton {A : Multiset (CF F)} {D : LocalFactors F} {t : ℕ}
    (H : Isobaric P τ A D t) (hr : (A.map CF.rk).sum = P.degree) (hc : A.card = 1) :
    Common (ofPiece P) 0 τ A P.degree D t := by
  apply primitive_weight_zero P hP
  refine ⟨H.analytic,?_,?_,H.pole,fun _ => ⟨H.arch,H.uniqueness⟩⟩
  · intro v i R e hR
    have hu := (part_irreducible P hP v R hR).1
    have ha := H.parts v i R e hR
    exact ⟨⟨hr,H.unitary⟩,⟨fun _ => hu,fun _ => hc⟩,ha.1,ha.2⟩
  · simpa only [Int.cast_zero,zero_div,add_zero] using H.shift

theorem isobaric_finite :
    ∃ s : Fin (P.degree ^ 2) → Gal(Qb/F), Function.Injective s ∧
      ∀ (A : Multiset (CF F)) (D : LocalFactors F) (t : ℕ)
        (χ : CF F → Gal(Qb/F) → ℂ),
        Isobaric P τ A D t →
        (∀ π ∈ A, TraceBound (χ π) π.rk) →
        (P.extend τ).rep.character 1 = (A.map χ).sum 1 →
        (∀ i j, (P.extend τ).rep.character (s i * s j) = (A.map χ).sum (s i * s j)) →
        Common (ofPiece P) 0 τ A P.degree D t := by
  have hp := P.absolute B hP τ
  let _ := Submodule.nontrivial_iff_ne_bot.mpr ((P.extend τ).part_iff.mpr hp).1
  let _ := (P.extend τ).irreducible.mpr hp
  have ht := finite_test (C := CF F) (P.extend τ).rep
  rw [P.rank_extend τ] at ht
  obtain ⟨s,hsi,hm⟩ := ht
  refine ⟨s,hsi,?_⟩
  intro A D t χ H hb h1 hg
  obtain ⟨hr,hc⟩ := hm A CF.rk χ (fun π _ => π.positive) hb h1 hg
  exact of_singleton P hP τ H hr hc

end
end Level23.LineB.Weight
