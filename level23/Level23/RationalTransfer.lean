module
public import Level23.RationalPlaces
public import Level23.ArtinDeterminant
public import Level23.IndexEuler
public import Level23.IndexPrime

/-!
# Turning the Artin theorem into statements about explicit prime products

The product indexed by positive rational primes is part of the conclusion.
We specify its factors by integral polynomials. Any finite set of rational
primes may be omitted. This is a deduction from the analytic input, which
is discharged in research/HeckeArtin.lean.
-/
@[expose] public section
open NumberField Polynomial
open scoped Classical
namespace Level23.Transfer
noncomputable section

def PolynomialL (P : Nat.Primes → ℤ[X]) : Prop :=
  ∀ S : Finset Nat.Primes, ∃ L : ℂ → ℂ, MeromorphicNFOn L Set.univ ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes => if p ∈ S then 1 else
        (((P p).map (Int.castRingHom ℂ)).eval ((p.val : ℂ) ^ (-s)))⁻¹) (L s)) ∧
    (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1/2 → AnalyticAt ℂ L s ∧ L s ≠ 0)

theorem eval_reversed {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (T : Module.End ℂ U) (x : ℂ) :
    T.charpoly.reverse.eval x = LinearMap.det (1 - x • T) := by
  let b := Module.finBasis ℂ U
  rw [← LinearMap.charpoly_toMatrix T b, Matrix.reverse_charpoly, Artin.eval_rev_det,
    ← LinearMap.det_toMatrix b, map_sub, map_smul, LinearMap.toMatrix_one]

theorem reindex_product (e : Nat.Primes ≃ Places ℚ) (D : Places ℚ → ℂ → ℂ)
    (hd : Continuation D) (P : Nat.Primes → ℤ[X])
    (h : ∀ (p : Nat.Primes) (s : ℂ), D (e p) s =
      ((P p).map (Int.castRingHom ℂ)).eval ((p.val : ℂ) ^ (-s))) :
    PolynomialL P := by
  intro S
  obtain ⟨L, hm, he, hn, hz⟩ := hd (S.map e.toEmbedding)
  refine ⟨L,hm,fun s hs => ?_,hn,hz⟩
  have hp := e.hasProd_iff.mpr (he s hs)
  simpa only [Function.comp_def, Equiv.toEmbedding_apply, Finset.mem_map,
    Equiv.injective e |>.eq_iff, exists_eq_right, h] using hp

open Artin.CubicFamily in
theorem cubic_product (m : Parameter)
    (ha : Analytic (rep m)) (P : Nat.Primes → ℤ[X])
    (hp : ∀ (p : Nat.Primes) (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
      [Q.LiesOver (Ideal.span {(p.val : ℤ)})] (g : Gal(L m/ℚ)),
      IsArithFrobAt ℤ g Q → HasEuler m Q g (P p)) : PolynomialL P := by
  obtain ⟨D, ⟨hw,hg,hd⟩,hL⟩ := ha
  apply reindex_product primeEquiv D hL P
  intro p s
  obtain ⟨w, hw⟩ := hw (primeEquiv p)
  obtain ⟨g, hg⟩ := hg w
  have := liesOver_primeEquiv p w
  obtain ⟨hr, he⟩ := hp p w.asIdeal g (frob_primeEquiv p w g hg)
  obtain ⟨hr', he'⟩ := hd (primeEquiv p) w hw g hg
  rw [he' s, norm_primeEquiv, ← he, eval_reversed]

open Artin.CubicFamily in
theorem squarefree_product (m : Parameter) (hs : Squarefree (Δ m)) (ha : Analytic (rep m)) :
    PolynomialL (fun p => @rootsDenominator m p.val ⟨p.property⟩) := by
  apply cubic_product m ha
  intro p Q hq hQ g hg
  exact @squarefree_all_factors m hs p.val ⟨p.property⟩ Q hq hQ g hg

open Artin.CubicFamily in
theorem explicit_product (m : Parameter) {a D : ℤ} (he : a ^ 2 * D = Δ m)
    (hs : Squarefree D) (ha : Analytic (rep m)) :
    PolynomialL (fun p => @explicitEuler m D p.val ⟨p.property⟩) := by
  apply cubic_product m ha
  intro p Q hq hQ g hg
  exact @all_factors_explicit m a D he hs p.val ⟨p.property⟩ Q hq hQ g hg

end
end Level23.Transfer

namespace Level23.Artin.CubicFamily

theorem nonsquare115 : ¬ IsSquare (((-2951 : ℤ) : ZMod 11)) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  rintro ⟨x, hx⟩
  have hn : x ≠ 0 := by
    intro he
    rw [he, mul_zero] at hx
    exact (by decide : (((-2951 : ℤ) : ZMod 11)) ≠ 0) hx
  have he := ZMod.pow_card_sub_one_eq_one hn
  change x ^ (2*5) = 1 at he
  rw [pow_mul, sq, ← hx] at he
  exact (by decide : (((-2951 : ℤ) : ZMod 11))^5 ≠ 1) he

/-- A repeated root modulo 11 but a quadratic Euler factor. -/
theorem index115 (Q : Ideal (𝓞 (L example115))) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(11 : ℤ)})] {g : Gal(L example115/ℚ)}
    (hg : IsArithFrobAt ℤ g Q) : HasEuler example115 Q g (1 - X^2) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have e := index_factor example115 factor115 squarefree115 11 (by decide) (by decide) Q hg
  rw [ite_eq_right nonsquare115] at e
  exact e

end Level23.Artin.CubicFamily
