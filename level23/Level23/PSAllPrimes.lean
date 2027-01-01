module
public import Level23.PSBridge
public import Level23.PSGlobalAction
public import Level23.PSMeasureMass

/-! All-prime comparison with the normalized principal series determined by the Euler data. -/
@[expose] public section
open NumberField IsDedekindDomain OMA.P_mo_398280_R1_H4
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSAll (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

open Automorphic Automorphic.Tensor

/-- At a good prime no choice of root or ordering is imposed. Triviality on
the units and the trace and determinant identities suffice. -/
theorem good_prime (hv : v ≠ place23) (χ ψ : LocalChar v)
    (hχ : trivialOnUnits χ) (hψ : trivialOnUnits ψ)
    (ht : χ (uniformizer v) + ψ (uniformizer v) = (e (prime v) : ℂ))
    (hd : χ (uniformizer v) * ψ (uniformizer v) = Classical.character (prime v)) :
    Matches χ ψ := by
  let P := parameter v
  have ht' := P.trace
  have hd' := P.determinant
  rw [ite_eq_right hv,← ht] at ht'
  rw [ite_eq_right hv,← hd] at hd'
  have he : (χ (uniformizer v) - P.first (uniformizer v)) *
      (χ (uniformizer v) - P.second (uniformizer v)) = 0 := by
    linear_combination hd' - χ (uniformizer v) * ht'
  rcases mul_eq_zero.mp he with h|h
  · have hx := sub_eq_zero.mp h
    rw [← hx] at ht'
    have hy := (add_left_cancel ht').symm
    rw [unramified_ext hχ P.first_unit hx,unramified_ext hψ (P.second_unit hv) hy]
    exact P.matches_local
  · have hx := sub_eq_zero.mp h
    rw [← hx,add_comm (P.first _)] at ht'
    have hy := (add_left_cancel ht').symm
    rw [unramified_ext hχ (P.second_unit hv) hx,unramified_ext hψ P.first_unit hy]
    exact (P.swap hv).matches_local

/-- Both genuine orderings at the prime of conductor 23. -/
theorem bad_prime :
    Matches 1 (centre place23) ∧ Matches (centre place23) 1 := by
  let P := parameter place23
  have h : Matches P.first P.second ∧ Matches P.second P.first :=
    ⟨P.matches_local,P.both_orders true⟩
  rwa [P.ramified.1,P.ramified.2] at h

theorem interchange (P : Param v) :
    Nonempty ((normalizedInduction P.first P.second).Equiv
      (normalizedInduction P.second P.first)) := by
  obtain ⟨T,_⟩ := P.matches_local
  obtain ⟨S,_⟩ := (show Matches P.second P.first from P.both_orders true)
  exact ⟨T.trans S.symm⟩

/-- The comparison at an arbitrary prime. The map on locally constant
Borel sections is onto all smooth automorphic vectors and preserves the
maximal-compact inner product. The normalized Hilbert map is unique. -/
theorem all_primes (v : Place) (P : Param v) (s : Bool) :
    Matches (P.ordered s).1 (P.ordered s).2 ∧
    Dense (orbitSpace v : Set (Yp v)) ∧
    (∀ x : Yp v, x ∈ orbitSpace v ↔ ∃ U : Subgroup (Mat v),
      IsOpen (U : Set (Mat v)) ∧ ∀ k ∈ U, primeAction v k x = x) ∧
    (∃! T : P.H ≃ₗᵢ[ℂ] Yp v,
      T P.unit = primeVector v 1 ∧ ∀ g x, T (P.π g x) = primeAction v g (T x)) ∧
    P.inducingEuler s = Orbit.localPolynomial petersson (Rat.HeightOneSpectrum.primesEquiv v) ∧
    (∃ i j : ℕ, HasExponent (P.ordered s).1 i ∧ HasExponent (P.ordered s).2 j ∧
      i + j = if v = place23 then 1 else 0) :=
  ⟨P.both_orders s,orbit_dense v,orbit_smooth,P.comparison,
    P.inducingEuler_hecke s petersson,P.conductor_exponents s⟩

theorem level23_models :
    ∃ F : ∀ v, Param v, (∀ v s, Matches ((F v).ordered s).1 ((F v).ordered s).2) ∧
      (∃! T : Global.Full F ≃ₗᵢ[ℂ] petersson.H,
        (∀ g x, T (Global.action F g x) = petersson.π g (T x)) ∧
        T (Global.pure F (Global.reference F)) = Tensor.scalar • petersson.vector) :=
  ⟨parameter,fun v s => (parameter v).both_orders s,Global.assemble parameter,
    ⟨Global.intertwines parameter,Global.assemble_reference parameter⟩,
    fun T h => Global.assemble_unique parameter T h.1 h.2⟩

end
end Level23.Adelic.Principal
