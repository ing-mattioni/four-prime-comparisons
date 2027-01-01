module
public import Level23.CellArtLifts
public import Level23.CellArtDet

/-! Local Euler determinants on the absolute Galois representation
twisted by the j-th power of the ℓ-adic cyclotomic character.
Our convention throughout is arithmetic Frobenius. -/
@[expose] public section
open NumberField Level23.Artin Polynomial
open scoped Classical
namespace Level23.LineB.Tate
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ

variable (ℓ j : ℕ) [Fact ℓ.Prime] {k : Type*} [Field k] (i : ℤ_[ℓ] →+* k)

def power : Absolute →* k :=
  (i.toMonoidHom.comp ((Units.coeHom ℤ_[ℓ]).comp (cyclo ℓ))) ^ j

theorem power_ne (g : Absolute) : power ℓ j i g ≠ 0 :=
  (Group.isUnit g).map (power ℓ j i) |>.ne_zero

def padicMap : ℤ_[ℓ] →+* AlgebraicClosure ℚ_[ℓ] :=
  (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
  [Algebra F Qbar] {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : Representation k Gal(F/ℚ) V)

abbrev realization := twist ρ (restriction F Qbar) (power ℓ j i)

variable {p : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 Qbar)) [Q.IsPrime]
  [Q.LiesOver (Ideal.span {(p : ℤ)})]

omit [Q.IsPrime] in
theorem pullback_map (J : Subgroup Gal(F/ℚ))
    (hJ : J ≤ (Q.under (𝓞 F)).inertia Gal(F/ℚ))
    (he : (Q.inertia Absolute).map (restriction F Qbar) = (Q.under (𝓞 F)).inertia Gal(F/ℚ)) :
    (Q.inertia Absolute ⊓ J.comap (restriction F Qbar)).map (restriction F Qbar) = J := by
  apply le_antisymm
  · rintro _ ⟨_,hg,rfl⟩
    exact hg.2
  intro t ht
  have hh := hJ ht
  rw [← he] at hh
  obtain ⟨g,hg,rfl⟩ := hh
  exact ⟨g,⟨hg,ht⟩,rfl⟩

theorem power_inertia (hne : p ≠ ℓ) :
    ∀ g ∈ Q.inertia Absolute, power ℓ j i g = 1 := by
  intro g hg
  rw [power,MonoidHom.pow_apply]
  change i (cyclo ℓ g).val ^ j = 1
  rw [cyclo_inertia ℓ Q hne hg,Units.val_one,map_one,one_pow]

theorem power_frob (hne : p ≠ ℓ) {g : Absolute} (hg : IsArithFrobAt ℤ g Q) :
    power ℓ j i g = (p : k)^j := by
  rw [power,MonoidHom.pow_apply]
  change i (cyclo ℓ g).val ^ j = _
  rw [cyclo_frob ℓ Q hne hg,map_natCast]

theorem absolute_fixed (hne : p ≠ ℓ) :
    Local.inv (realization ℓ j i F ρ) (Q.inertia Absolute) =
      Local.inv ρ ((Q.under (𝓞 F)).inertia Gal(F/ℚ)) :=
  fixed ρ _ _ (inertia_surj F Q) (power_inertia ℓ j i Q hne)

theorem absolute_lower (hne : p ≠ ℓ) (d : ℕ) :
    Local.inv (realization ℓ j i F ρ)
        (Q.inertia Absolute ⊓ (lowerRamification (Q.under (𝓞 F)) d).comap (restriction F Qbar)) =
      Local.inv ρ (lowerRamification (Q.under (𝓞 F)) d) := by
  have h := lowerRamification_antitone (Q.under (𝓞 F)) (Nat.zero_le d)
  rw [lowerRamification_zero] at h
  exact fixed ρ _ _ (pullback_map F Q _ h (inertia_surj F Q))
    (fun g hg => power_inertia ℓ j i Q hne g hg.1)

theorem absolute_factor [FiniteDimensional k V] (hne : p ≠ ℓ)
    {g : Absolute} (hg : IsArithFrobAt ℤ g Q)
    (hs : ∀ x ∈ Local.inv ρ ((Q.under (𝓞 F)).inertia Gal(F/ℚ)),
      ρ (restriction F Qbar g) x ∈ Local.inv ρ ((Q.under (𝓞 F)).inertia Gal(F/ℚ))) :
    ∃ ht : ∀ x ∈ Local.inv (realization ℓ j i F ρ) (Q.inertia Absolute),
      realization ℓ j i F ρ g x ∈ Local.inv (realization ℓ j i F ρ) (Q.inertia Absolute),
      Local.factor (realization ℓ j i F ρ) (Q.inertia Absolute) g ht =
        (Local.factor ρ _ (restriction F Qbar g) hs).comp (C ((p : k)^j) * X) := by
  obtain ⟨ht,he⟩ := determinant ρ _ _ (inertia_surj F Q) (power_inertia ℓ j i Q hne) g hs
  rw [power_frob ℓ j i Q hne hg] at he
  exact ⟨ht,he⟩

end
end Level23.LineB.Tate
