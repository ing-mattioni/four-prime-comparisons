module
public import Level23.CellArtTwist

/-! Conductors of twists computed in the finite extension through
which the inertia action factors. The weights on ramification groups
belong to this finite extension, never to the infinite absolute group. -/
@[expose] public section
open NumberField Level23.Artin Module
open scoped Classical
namespace Level23.LineB.Tate
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
  [Algebra F Qbar] {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (r : Representation K Absolute V)
  (Q : Ideal (𝓞 Qbar))

def lowerOver (d : ℕ) : Subgroup Absolute :=
  Q.inertia Absolute ⊓ (lowerRamification (Q.under (𝓞 F)) d).comap (restriction F Qbar)

def defectAt (d : ℕ) : ℕ :=
  finrank K V - finrank K (Local.inv r (lowerOver F Q d))

def swanAt (d : ℕ) : ℚ :=
  (Nat.card (lowerRamification (Q.under (𝓞 F)) (d+1)) : ℚ) /
    Nat.card ((Q.under (𝓞 F)).inertia Gal(F/ℚ)) * defectAt F r Q (d+1)

def exponentAt : ℚ := defectAt F r Q 0 + ∑ᶠ d, swanAt F r Q d

variable [Q.IsPrime]

theorem lower_zero : lowerOver F Q 0 = Q.inertia Absolute := by
  rw [lowerOver,lowerRamification_zero,inf_eq_left,← Subgroup.map_le_iff_le_comap]
  exact (inertia_surj F Q).le

theorem lower_image (d : ℕ) :
    (lowerOver F Q d).map (restriction F Qbar) = lowerRamification (Q.under (𝓞 F)) d := by
  have h := lowerRamification_antitone (Q.under (𝓞 F)) (Nat.zero_le d)
  rw [lowerRamification_zero] at h
  exact pullback_map F Q _ h (inertia_surj F Q)

variable (ℓ j : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* K)
    {p : ℕ} [Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]

/-- On absolute inertia the twisted action factors through the *same*
finite Galois quotient as the original Artin action. -/
theorem inertia_action (ρ : Representation K Gal(F/ℚ) V) (hne : p ≠ ℓ)
    {g : Absolute} (hg : g ∈ Q.inertia Absolute) :
    realization ℓ j i F ρ g = ρ (restriction F Qbar g) := by
  change power ℓ j i g • ρ (restriction F Qbar g) = _
  rw [power_inertia ℓ j i Q hne g hg,one_smul]

open Corner
variable {X k : Type*} [Field k] [CharZero k] [CharZero K]
  [Fintype X] [DecidableEq X] {σ : Gal(F/ℚ) →* Equiv.Perm X}
  (P : Piece σ k) (ι : k →+* K)

theorem defect_twist (hne : p ≠ ℓ) (d : ℕ) :
    defectAt F (realization ℓ j i F (P.extend ι).rep) Q d =
      P.defect (lowerRamification (Q.under (𝓞 F)) d) := by
  rw [defectAt,lowerOver,absolute_lower ℓ j i F _ Q hne d,← P.defect_extend _ ι]
  rfl

theorem swan_twist (hne : p ≠ ℓ) :
    swanAt F (realization ℓ j i F (P.extend ι).rep) Q =
      P.swanTerm (Q.under (𝓞 F)) := by
  funext d
  rw [swanAt,defect_twist F Q ℓ j i P ι hne]
  rfl

theorem exponent_twist (hne : p ≠ ℓ) :
    exponentAt F (realization ℓ j i F (P.extend ι).rep) Q =
      P.exponent (Q.under (𝓞 F)) := by
  rw [exponentAt,swan_twist F Q ℓ j i P ι hne,defect_twist F Q ℓ j i P ι hne,
    lowerRamification_zero]
  rfl

end
end Level23.LineB.Tate
