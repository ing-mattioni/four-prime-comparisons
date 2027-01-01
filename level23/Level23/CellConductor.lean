module
public import Level23.CellAdic
public import Level23.CellArtTheorem
public import Level23.UniqArtTrace

/-! Conductors of all the cyclotomic twists of a simple representation
of the splitting quotient. In particular these exponents are integral. -/
@[expose] public section
open NumberField Module
open scoped Classical TensorProduct ComplexConjugate
namespace Level23.Cell
noncomputable section
open Artin Artin.CubicFamily Artin.CubicFamily.Split ArtinExtension Reciprocity LineB LineB.Tate

section
variable {G k V : Type} [Group G] [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (R : Representation k G V)
    (I : Subgroup G) [Fintype G] [FiniteDimensional k V]

theorem trace_average : LinearMap.trace k V (average R I) = (finrank k (Local.inv R I) : k) := by
  let a := (average R I).codRestrict (Local.inv R I) (proj R I).1
  have ha : a.comp (Local.inv R I).subtype = LinearMap.id := by
    exact LinearMap.ext fun x => Subtype.ext ((proj R I).2 _ x.property)
  exact Local.trace_image a _ ha

theorem fixed_dimension (K : Type) [Field K] [CharZero K] [Algebra k K] :
    finrank K (Local.inv (extend K R) I) = finrank k (Local.inv R I) := by
  have he : Module.End.baseChangeHom k K V (average R I) = average (extend K R) I := by
    simp only [average,map_smul,map_sum]
    rw [← algebraMap_smul K (Fintype.card I : k)⁻¹,map_inv₀,map_natCast]
    rfl
  apply Nat.cast_injective (R := K)
  rw [← trace_average,← he,← map_natCast (algebraMap k K),← trace_average]
  exact LinearMap.trace_baseChange _ _
end

local notation "Qbar" => AlgebraicClosure ℚ
local instance (m : Parameter) : Algebra (L m) Qbar := (Geom.embed m).toAlgebra
variable {m : Parameter} {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    {M : Factors} {π : Partner m} {d : Kind} (ρ : Representation k Absolute V)

def ConductorAt (m : Parameter) (ℓ N : ℕ) : Prop :=
  N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], p ≠ ℓ →
    ∀ Q : Ideal (𝓞 Qbar), ∀ [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})],
      (∀ a, swanAt (L m) ρ Q a = 0) ∧ (N.factorization p : ℚ) = exponentAt (L m) ρ Q

theorem conductor_data (a : Corresponds ρ d M π) (ℓ j : ℕ) [Fact ℓ.Prime]
    (i : ℤ_[ℓ] →+* k) (σ : k →+* ℂ) :
    ConductorAt (cyclotomic ρ ℓ j i) m ℓ π.conductor := by
  have := a.finite
  let _ := σ.toAlgebra
  obtain ⟨R,⟨hr,ha⟩,_⟩ := a.arithmetic
  subst ρ
  have hc := (ha σ).conductor
  refine ⟨hc.1,?_⟩
  intro p hp hne Q hQ hpQ
  let W := Q.under (𝓞 (L m))
  have : W.IsMaximal := maximal_under (L m) Q p
  have : W.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.tower_bot Q _ _
  let Y := realization ℓ j i (L m) R
  have he (d : ℕ) : defectAt (L m) Y Q d = fixedDefect (extend ℂ R) (lowerRamification W d) := by
    rw [defectAt,lowerOver,absolute_lower ℓ j i _ _ Q hne d,fixedDefect,Module.finrank_baseChange]
    exact congrArg (fun n => finrank k V - n) (fixed_dimension R (lowerRamification W d) ℂ).symm
  have ht := tame_all m p W
  have hz (d : ℕ) : swanAt (L m) Y Q d = 0 := by
    have hh := bot_unique ((lowerRamification_antitone W (Nat.succ_pos d)).trans ht.le)
    rw [swanAt,he,hh,fixedDefect_bot,Nat.cast_zero,mul_zero]
  refine ⟨hz,?_⟩
  change _ = exponentAt (L m) Y Q
  rw [exponentAt,he,lowerRamification_zero,(hc.2 p W).2,artinExponent,
    swanExponent_of_tame _ _ ht]
  simp only [hz,finsum_zero]

theorem conjugation (a : Corresponds ρ d M π) (ℓ j : ℕ) [Fact ℓ.Prime]
    (i : ℤ_[ℓ] →+* k) (v : Qbar →ₐ[ℚ] ℂ) (c : Absolute) (hc : ∀ x, v (c x) = conj (v x)) :
    LinearMap.trace k V (cyclotomic ρ ℓ j i c) = (-1 : k)^j * d.value := by
  obtain ⟨e⟩ := a.model
  change LinearMap.trace k V (power ℓ j i c • ρ c) = _
  rw [power_conj ℓ j i v hc,map_smul,smul_eq_mul,trace_value v c hc e]

end
end Level23.Cell
