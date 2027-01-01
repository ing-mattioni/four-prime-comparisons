module
public import Level23.SplBridgePackage
public import Level23.SplBridgeEulerTest

/-! A finite criterion for the cuspidal extraction in degree zero.
The analytic and arithmetic isobaric comparison remains an assumption. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.LineB.Weight
noncomputable section
open Corner Character

variable {F B : Fld} [NumberField F] [NumberField B] {X : Type}
  [Fintype X] [DecidableEq X] {σ : Gal(Qb/F) →* Equiv.Perm X}
  (P : Piece σ B) [Forms] [Data]

theorem isobaric_euler (hP : (P.extend (algebraMap B Qb)).Simple) (τ : B →+* ℂ) :
    ∃ s : Fin (P.degree ^ 2) → Gal(Qb/F), Function.Injective s ∧
      ∀ (A : Multiset (CF F)) (D : LocalFactors F) (t : ℕ)
        (U : CF F → Gal(Qb/F) → Polynomial ℂ),
        Isobaric P τ A D t →
        (∀ π ∈ A, PolynomialBound (U π) π.rk) →
        (∀ g, g = 1 ∨ (∃ i j, g = s i * s j) →
          (reciprocal (P.extend τ).rep g).coeff 1 = ((A.map (fun π => U π g)).prod).coeff 1) →
        Common (ofPiece P) 0 τ A P.degree D t := by
  obtain ⟨s,hsi,hm⟩ := isobaric_finite P hP τ
  refine ⟨s,hsi,?_⟩
  intro A D t U H hb ht
  have he {g : Gal(Qb/F)} := sum_of_test (P.extend τ).rep A U (fun i hi => (hb i hi).constant) (g := g)
  exact hm A D t (fun π => linear (U π)) H (fun π hπ => (hb π hπ).rank)
    (he (ht 1 (.inl rfl))) (fun i j => he (ht _ (.inr ⟨i,j,rfl⟩)))

end
end Level23.LineB.Weight
