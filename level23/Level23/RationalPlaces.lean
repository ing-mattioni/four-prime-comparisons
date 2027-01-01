module

public import Level23.AnalyticTransfer
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
# Rational finite places and arithmetic Frobenius

The equivalence used here is Mathlib's identification of the height-one
spectrum of the integral closure of ℤ in ℚ with the natural primes. We
compare the prime ideals, norms and Frobenius congruences on both sides.
-/

@[expose] public section

open NumberField IsDedekindDomain
namespace Level23.Transfer
noncomputable section

def primeEquiv : Nat.Primes ≃ Places ℚ :=
  Rat.HeightOneSpectrum.primesEquiv.symm

theorem primeEquiv_ideal (p : Nat.Primes) :
    (primeEquiv p).asIdeal = Ideal.span {(p.val : 𝓞 ℚ)} := by
  change (Ideal.span {(p.val : ℤ)}).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm = _
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

theorem norm_primeEquiv (p : Nat.Primes) : (primeEquiv p).asIdeal.absNorm = p.val := by
  rw [primeEquiv_ideal, Ideal.absNorm_span_natCast, RingOfIntegers.rank,
    Module.finrank_self, pow_one]

theorem primeEquiv_under (p : Nat.Primes) :
    (primeEquiv p).asIdeal.under ℤ = Ideal.span {(p.val : ℤ)} := by
  have hb : Function.Bijective (algebraMap ℤ (𝓞 ℚ)) :=
    ⟨Rat.int_algebraMap_injective (𝓞 ℚ), Rat.int_algebraMap_surjective (𝓞 ℚ)⟩
  have he : (primeEquiv p).asIdeal =
      (Ideal.span {(p.val : ℤ)}).map (algebraMap ℤ (𝓞 ℚ)) := by
    rw [primeEquiv_ideal, Ideal.map_span, Set.image_singleton, map_natCast]
  rw [he, Ideal.under_def, Ideal.comap_map_of_bijective _ hb]

variable (p : Nat.Primes) {F : Type} [Field F] [NumberField F] (w : Places F)
    [w.asIdeal.LiesOver (primeEquiv p).asIdeal]

theorem liesOver_primeEquiv : w.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) := by
  have : (primeEquiv p).asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) :=
    ⟨(primeEquiv_under p).symm⟩
  exact Ideal.LiesOver.trans w.asIdeal (primeEquiv p).asIdeal _

include p in
theorem frob_primeEquiv [IsGalois ℚ F] (g : Gal(F/ℚ)) (hg : IsArithFrobAt (𝓞 ℚ) g w.asIdeal) :
    IsArithFrobAt ℤ g w.asIdeal := by
  have := liesOver_primeEquiv p w
  have he : Nat.card (ℤ ⧸ w.asIdeal.under ℤ) = Nat.card ((𝓞 ℚ) ⧸ w.asIdeal.under (𝓞 ℚ)) := by
    rw [← w.asIdeal.over_def (Ideal.span {(p.val : ℤ)}), Int.card_ideal_quot,
      ← w.asIdeal.over_def (primeEquiv p).asIdeal]
    exact (norm_primeEquiv p).symm
  intro x
  rw [he]
  exact hg x

end
end Level23.Transfer
