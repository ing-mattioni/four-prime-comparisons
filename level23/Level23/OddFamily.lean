module
public import Level23.CubicIndInfinitude
public import Level23.ConductorCubic
public import Level23.SymmetricInduction

/-! Infinitely many imaginary quadratic bases for odd irreducible induced
Artin representations. Squarefreeness is used only for the conductor formula. -/
@[expose] public section
open NumberField Representation Level23.Monomial
namespace Level23.Artin.CubicFamily
noncomputable section
variable (m : Parameter)

def datum : CubicDatum (L m) where
  F := ⟨1, 0, -1, -(m.val : ℤ)⟩
  monic := rfl
  x := r m
  coeff₂ := by simp [sum m]
  coeff₁ := by
    push_cast
    linear_combination pair m 0 1 (by decide) - (r m 0 + r m 1) * sum m
  coeff₀ := by
    push_cast
    linear_combination r m 0 * r m 1 * sum m - r m 0 * pair m 0 1 (by decide) + equation_int m 0
  σ := action m
  faithful := action_injective m
  action := r_action m

def Δ : ℤ := 4 - 27 * (m.val : ℤ)^2

theorem discr_datum : (datum m).F.discr = Δ m := by
  simp [Cubic.discr, datum, Δ]

def rep := complexStd (action m)

theorem conductor (hs : Squarefree (Δ m)) : IsArtinConductor (rep m) (Δ m).natAbs := by
  rw [← discr_datum] at hs ⊢
  exact (datum m).conductor hs

theorem odd (τ : L m →+* ℂ) (c : Gal(L m/ℚ)) (hc : ∀ x, τ (c x) = starRingEnd ℂ (τ x)) :
    LinearMap.trace ℂ _ (rep m c) = 0 ∧ LinearMap.det (rep m c) = -1 := by
  apply (datum m).odd _ τ c hc
  rw [discr_datum, Δ]
  have h := discriminant_neg m
  unfold discriminant at h
  exact_mod_cast h

theorem fixing_eq : (E m).fixingSubgroup = SymmetricInduction.alternating (action m) := by
  ext g
  rw [mem_E, SymmetricInduction.mem]

theorem induced :
    ∃ ψ : (E m).fixingSubgroup →* ℂ, orderOf ψ = 3 ∧
      Nonempty ((ind (E m).fixingSubgroup.subtype (line ψ)).Equiv (rep m)) := by
  rw [fixing_eq]
  exact (SymmetricInduction.classify (action m) (action_surjective m)).2.2

structure OddInduced : Prop where
  imaginary : NumberField.IsTotallyComplex (E m)
  quadratic : Module.finrank ℚ (E m) = 2
  cubic : Module.finrank (E m) (L m) = 3
  cyclic : IsCyclic Gal(L m/E m)
  unramified : Algebra.Unramified (𝓞 (E m)) (𝓞 (L m)) ∧ IsUnramifiedAtInfinitePlaces (E m) (L m)
  simple : (rep m).IsIrreducible
  parity : ∀ (τ : L m →+* ℂ) (c : Gal(L m/ℚ)), (∀ x, τ (c x) = starRingEnd ℂ (τ x)) →
    LinearMap.trace ℂ _ (rep m c) = 0 ∧ LinearMap.det (rep m c) = -1
  character : ∃ ψ : (E m).fixingSubgroup →* ℂ, orderOf ψ = 3 ∧
    Nonempty ((ind (E m).fixingSubgroup.subtype (line ψ)).Equiv (rep m))

theorem oddInduced : OddInduced m :=
  ⟨imaginary m, quadratic m, cubic m, cyclic m, everywhere_unramified m,
    complexStd_irreducible (action m) (action_surjective m), odd m, induced m⟩

theorem infinitely_many :
    ∃ f : ℕ → Parameter, (∀ i j, i ≠ j → ¬ Nonempty (E (f i) ≃ₐ[ℚ] E (f j)) ∧
       ¬ Nonempty (L (f i) ≃ₐ[ℚ] L (f j))) ∧
      ∀ i, OddInduced (f i) := by
  obtain ⟨f,hf⟩ := infinite_towers
  exact ⟨f,hf,fun _ => oddInduced _⟩

end
end Level23.Artin.CubicFamily
