module
public import Level23.Rec130Shift
public import Level23.Span128Realization
public import Level23.CellAdic

/-! Local comparison for signed Tate powers. The parameter j may be
negative. All determinants are taken on absolute inertia invariants. -/
@[expose] public section
open Level23.Artin Level23.Reciprocity Level23.Cell NumberField Polynomial
namespace Level23.LineB.Baez
noncomputable section

open Tate Density
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k) (j : ℤ)

def multiplier : Absolute →* k := (Units.coeHom k).comp ((character ℓ i)^j)

theorem multiplier_apply (g : Absolute) :
    multiplier ℓ i j g = (i (cyclo ℓ g).val) ^ j := by
  change (((character ℓ i)^j) g).val = _
  rw [MonoidHom.zpow_apply,Units.val_zpow_eq_zpow_val]
  rfl

def signed (ρ : Representation k Absolute V) : Representation k Absolute V :=
  twist ρ (MonoidHom.id _) (multiplier ℓ i j)

theorem restrict_weight {Γ : Type} [Group Γ] (q : Absolute →* Γ)
    (ρ : Representation k Γ V) :
    (weight ρ j).comp (joint q ℓ i) = signed ℓ i j (ρ.comp q) := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  change weight ρ j (joint q ℓ i g) v = multiplier ℓ i j g • ρ (q g) v
  rw [weight_apply,multiplier_apply]
  rfl

theorem radius_even (p : Nat.Primes) : radius (2*j) p = (p.val : ℂ)^j := by
  rw [radius,center,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0),
    Complex.cpow_intCast]

theorem signed_match [FiniteDimensional k V]
    {ρ : Representation k Absolute V} {σ : k →+* ℂ} {M : Factors}
    (h : LocalMatch ρ σ ℓ M) :
    LocalMatch (signed ℓ i j ρ) σ ℓ (shift (2*j) M) := by
  unfold signed
  intro p hne Q hQ hp
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨hex,hf⟩ := h p hne Q
  refine ⟨hex,?_⟩
  intro g hg
  obtain ⟨hu,he⟩ := hf g hg
  have unram : ∀ t ∈ Q.inertia Absolute, multiplier ℓ i j t = 1 := by
    intro t ht
    rw [multiplier_apply,cyclo_inertia ℓ Q hne ht,Units.val_one,map_one,one_zpow]
  have value : multiplier ℓ i j g = (p.val : k)^j := by
    rw [multiplier_apply,cyclo_frob ℓ Q hne hg,map_natCast]
  obtain ⟨ht,hh⟩ := determinant ρ (MonoidHom.id Absolute) (multiplier ℓ i j)
    (Subgroup.map_id (Q.inertia Absolute)) unram g hu
  refine ⟨ht,?_⟩
  rw [hh,Polynomial.map_comp]
  change ((Local.factor ρ (Q.inertia _) g hu).map σ).comp _ = _
  rw [he,Polynomial.map_mul,map_C,
    map_X,value,map_zpow₀,map_natCast]
  simp only [shift,radius_even]

open CubicFamily CubicFamily.Split CubicFamily.Split.ArtinExtension
variable [CharZero k] {m : Parameter} {ρ : Representation k Absolute V}
    {d : Kind} {M : Factors} {π : Partner m}

theorem signed_local (a : Corresponds ρ d M π) (σ : k →+* ℂ) :
    letI := a.finite
    LocalMatch (signed ℓ i j ρ) σ ℓ (shift (2*j) M) := by
  have := a.finite
  apply signed_match
  have hh := absolute_match ρ a ℓ 0 i σ
  have eq : cyclotomic ρ ℓ 0 i = ρ := by
    apply MonoidHom.ext
    intro g
    change power ℓ 0 i g • ρ g = _
    rw [power,MonoidHom.pow_apply,pow_zero,one_smul]
  rw [eq,show tate M 0 = M by simp [tate]] at hh
  exact hh

end
end Level23.LineB.Baez
