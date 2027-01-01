module
public import Level23.GeoOfPiece
public import Level23.GeoChoice

/-! No place, extension of an embedding, algebraic closure comparison,
matrix presentation or irreducibility hypothesis needs to be supplied
for the absolutely primitive degree-zero corollary. Isobaric comparison
and its analytic properties remain explicit pointwise assumptions. -/
@[expose] public section
open NumberField
open scoped Classical
namespace Level23.LineB.Weight
noncomputable section
open Corner
attribute [local instance] Place.prime

variable {F : Fld} [NumberField F] {E : Type} [Field E] [NumberField E]

section
theorem choices (F : Fld) (v : Place E) (τ : E →+* ℂ) :
    ∃ σ : PadicAlgCl v.ℓ ≃+* ℂ, (∀ a, σ (v.j a) = τ a) ∧
      Nonempty (Qb ≃ₐ[F] AlgebraicClosure F) := by
  obtain ⟨σ,h⟩ := exists_padicAlgCl_equiv v.ℓ τ v.j
  exact ⟨σ,h,closure_equiv_over F⟩

theorem places (E : Type) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ v : Place E, v.ℓ = ℓ :=
  ⟨⟨ℓ,(IsAlgClosed.lift : E →ₐ[ℚ] PadicAlgCl ℓ).toRingHom⟩,rfl⟩
end

variable [Forms] [Data]

theorem for_embedding {M : Motive F E} {w : ℤ} {τ : E →+* ℂ} {A : Multiset (CF F)}
    {n : ℕ} {D : LocalFactors F} {t : ℕ}
    (H : Comparison M w τ A n D t)
    (models : ∀ v : Place E, ∃ R, M.IsPart v w (n := n) R)
    (v : Place E) (hs : SimplePart (M.ρ v) ((M.X.degree v (w - 2 * M.m)).map (M.π v))) :
    Common M w τ A n D t := by
  obtain ⟨σ,e,_⟩ := choices F v τ
  exact extract H models v σ e hs

variable {B : Fld} [NumberField B] {X : Type} [Fintype X] [DecidableEq X]
  {σ : Gal(Qb/F) →* Equiv.Perm X} (P : Piece σ B)

theorem primitive_weight_zero (hP : (P.extend (algebraMap B Qb)).Simple)
    (τ : B →+* ℂ) {A : Multiset (CF F)} {D : LocalFactors F} {t : ℕ}
    (H : Comparison (ofPiece P) 0 τ A P.degree D t) :
    Common (ofPiece P) 0 τ A P.degree D t := by
  obtain ⟨v,_⟩ := places B 2
  exact for_embedding H (part_exists P) v (part_simple P hP v)

end
end Level23.LineB.Weight
