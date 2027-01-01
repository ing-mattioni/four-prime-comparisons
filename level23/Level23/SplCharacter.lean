module
public import Level23.GeoPacket

/-! Quadratic GL₁: the actual idèle class character of the lift.
At every finite place compute its conductor and its Euler polynomial. -/
@[expose] public section
open NumberField Polynomial
open scoped Classical
namespace Level23.Adelic.Uniform
noncomputable section
open Reciprocity
open Principal (trivialOnUnits charEuler HasExponent exponent_zero)

local instance factSplCharacter (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

namespace Datum
variable (D : Datum) (v : Place)

theorem one_dimensional : OneAutomorphic D.ω := by
  refine ⟨D.props.unitary,heckeSimple _,?_,?_,?_,no_flag⟩
  · have hc : Continuous (fun t : Aˣ => D.ω (QuotientGroup.mk t)) :=
      D.ω.continuous.comp QuotientGroup.continuous_mk
    change Continuous (fun p : Aˣ × ℂ => D.ω (QuotientGroup.mk p.1) * p.2)
    exact (hc.comp continuous_fst).mul continuous_snd
  · intro t z
    change ‖D.ω (QuotientGroup.mk t) * z‖ = ‖z‖
    rw [norm_mul,D.props.unitary,one_mul]
  · intro q z
    have he : (QuotientGroup.mk q.val : IdeleClassGroup ℤ ℚ) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr q.property
    change D.ω (QuotientGroup.mk q.val) * z = z
    rw [he,map_one,one_mul]

theorem omega_units : trivialOnUnits (atPrime D.ω v) ↔ ¬ prime v ∣ D.N := by
  let _ := D.spec v
  constructor
  · intro h hv
    obtain ⟨x,hx,he⟩ := Spec.ω_bad (v := v) hv
    have e := (h x hx).symm.trans he
    norm_num at e
  · exact fun h => Spec.ω_good (v := v) h

theorem omega_exponent : HasExponent (atPrime D.ω v) (D.N.factorization (prime v)) := by
  let _ := D.spec v
  rw [← D.level_exponent v]
  split
  · rename_i h
    constructor
    · intro t _ ht
      rw [pow_one] at ht
      exact Spec.ω_small (v := v) t (ht.trans_lt Padic.norm_p_lt_one)
    intro n hn
    by_contra! h'
    obtain rfl : n = 0 := by omega
    exact (D.omega_units v).mp ((exponent_zero _).mp ⟨hn,fun k _ => Nat.zero_le k⟩) h
  · exact (exponent_zero _).mpr ((D.omega_units v).mpr ‹_›)

theorem omega_euler :
    charEuler (atPrime D.ω v) = 1 - C (D.χ (prime v)) * X := by
  rw [charEuler,D.omega_units]
  split
  · rename_i h
    rw [← D.localω_prime v h]
    rfl
  · rename_i h
    rw [D.χ_zero _ (Rat.HeightOneSpectrum.primesEquiv v).property (not_not.mp h)]
    simp

def HasHeckeConductor (χ : HeckeChar) (n : ℕ) : Prop :=
  0 < n ∧ ∀ w, HasExponent (atPrime χ w) (n.factorization (prime w))

theorem omega_conductor : ∃! n, HasHeckeConductor D.ω n := by
  refine ⟨D.N,⟨D.positive,D.omega_exponent⟩,?_⟩
  intro n hn
  apply Nat.factorization_inj hn.1.ne' D.positive.ne'
  ext p
  by_cases hp : p.Prime
  · let w : Place := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
    have e : prime w = p := congrArg Subtype.val
      (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,hp⟩)
    rw [← e]
    exact (hn.2 w).unique (D.omega_exponent w)
  simp [Nat.factorization_eq_zero_of_not_prime _ hp]

def heckeConductor := D.omega_conductor.choose

theorem heckeConductor_eq : D.heckeConductor = D.N :=
  (D.omega_conductor.choose_spec.2 D.N ⟨D.positive,D.omega_exponent⟩).symm

def omegaFactors : Factors where
  poly p := charEuler (atPrime D.ω (Rat.HeightOneSpectrum.primesEquiv.symm p))
  scale s := (↑(Real.sqrt D.heckeConductor) : ℂ) ^ s *
    Complex.Gammaℝ (s + if atReal D.ω (-1) = -1 then 1 else 0)

theorem omega_polynomial (p : Nat.Primes) : D.omegaFactors.poly p = 1 - C (D.χ p.val) * X := by
  let v : Place := Rat.HeightOneSpectrum.primesEquiv.symm p
  have he : prime v = p.val := congrArg Subtype.val
    (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p)
  exact (D.omega_euler v).trans (by rw [he])

end Datum
end
end Level23.Adelic.Uniform
