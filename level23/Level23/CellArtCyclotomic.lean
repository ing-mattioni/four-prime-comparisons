module
public import Level23.SplBridgePackage
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-! The actual ℓ-adic cyclotomic character of the absolute Galois group
is unramified at p ≠ ℓ. Arithmetic Frobenius acts by p. -/
@[expose] public section
open NumberField Level23.Artin Polynomial
open scoped Classical
namespace Level23.LineB.Tate
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ

variable (ℓ : ℕ) [Fact ℓ.Prime]

def cyclo : Absolute →* ℤ_[ℓ]ˣ :=
  (cyclotomicCharacter Qbar ℓ).comp (MulSemiringAction.toRingAut Absolute Qbar)

theorem cyclo_continuous : Continuous (cyclo ℓ) :=
  cyclotomicCharacter.continuous ℓ ℚ Qbar

variable {p : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 Qbar)) [Q.IsPrime]
  [Q.LiesOver (Ideal.span {(p : ℤ)})]

include p in
theorem reduction (hne : p ≠ ℓ) (i : ℕ) {ζ : Qbar} (h : IsPrimitiveRoot ζ (ℓ^i)) :
    IsPrimitiveRoot (Ideal.Quotient.mk Q h.toInteger) (ℓ^i) := by
  have hn : (ℓ : 𝓞 Qbar ⧸ Q) ≠ 0 := by
    intro he
    have hm : (ℓ : ℤ) ∈ Ideal.span {(p : ℤ)} := by
      rw [Ideal.over_def Q (Ideal.span {(p : ℤ)}),Ideal.mem_under, map_natCast,
        ← Ideal.Quotient.eq_zero_iff_mem,map_natCast]
      exact he
    rw [Ideal.mem_span_singleton,Int.natCast_dvd_natCast,
      Nat.prime_dvd_prime_iff_eq (Fact.out) (Fact.out)] at hm
    exact hne hm
  let : NeZero ((ℓ^i : ℕ) : 𝓞 Qbar ⧸ Q) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero i hn⟩
  apply isRoot_cyclotomic_iff.mp
  rw [← map_cyclotomic _ (Ideal.Quotient.mk Q)]
  exact (h.toInteger_isPrimitiveRoot.isRoot_cyclotomic (NeZero.pos _)).map

theorem cyclo_value (hne : p ≠ ℓ) (g : Absolute) (d : ℕ)
    (hg : ∀ x : 𝓞 Qbar, g • x - x^d ∈ Q) :
    (cyclo ℓ g).val = (d : ℤ_[ℓ]) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro i
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar (ℓ^i)
  have hc : g • hζ.toInteger = hζ.toInteger ^ ((cyclo ℓ g).val.toZModPow i).val := by
    apply RingOfIntegers.ext
    exact cyclotomicCharacter.spec ℓ g.toRingEquiv ζ hζ.pow_eq_one
  have he := (Ideal.Quotient.eq (I := Q)).mpr (hg hζ.toInteger)
  have ht := reduction ℓ Q hne i hζ
  rw [hc,map_pow,map_pow,(ht.isOfFinOrder (NeZero.ne _)).pow_inj_mod,
    ← ht.eq_orderOf,← ZMod.natCast_eq_natCast_iff',ZMod.natCast_zmod_val] at he
  rw [map_natCast]
  exact he

theorem cyclo_frob (hne : p ≠ ℓ) {g : Absolute} (hg : IsArithFrobAt ℤ g Q) :
    (cyclo ℓ g).val = (p : ℤ_[ℓ]) := by
  apply cyclo_value ℓ Q hne
  intro x
  have he := hg x
  rw [← Ideal.over_def Q (Ideal.span {(p : ℤ)}),Int.card_ideal_quot] at he
  exact he

theorem cyclo_inertia (hne : p ≠ ℓ) {g : Absolute} (hg : g ∈ Q.inertia Absolute) :
    cyclo ℓ g = 1 := by
  apply Units.ext
  simpa only [Nat.cast_one,Units.val_one] using
    cyclo_value ℓ Q hne g 1 (fun x => by rw [pow_one]; exact Ideal.mem_inertia.mp hg x)

end
end Level23.LineB.Tate
