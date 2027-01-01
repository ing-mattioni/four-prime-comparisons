module
public import Level23.UniPSTransport
public import Level23.UniFamily

/-! The two inducing characters are locally constant, and for every member
of the cubic family both have order dividing six. -/
@[expose] public section
open NumberField
open scoped Classical
noncomputable section

namespace Level23.Adelic.Uniform.Param
variable {v : Place} [Spec v] (P : Param v)

theorem ordered_lc (s : Bool) :
    IsLocallyConstant (P.ordered s).1 ∧ IsLocallyConstant (P.ordered s).2 := by
  have ha := Principal.smooth_of_small v P.first (fun t h =>
    P.first_unit t (Principal.unit_of_small v t h))
  have hb := Principal.smooth_of_small v P.second P.second_small
  cases s
  · exact ⟨ha,hb⟩
  exact ⟨hb,ha⟩

theorem sixth_of_uniformizer (ha : P.first (uniformizer v) ^ 6 = 1) (s : Bool) :
    (P.ordered s).1 ^ 6 = 1 ∧ (P.ordered s).2 ^ 6 = 1 := by
  have h₁ : P.first ^ 6 = 1 := by
    apply Principal.unramified_ext
      (fun t ht => by rw [MonoidHom.pow_apply,P.first_unit t ht,one_pow]) (fun _ _ => rfl)
    rw [MonoidHom.pow_apply,ha,MonoidHom.one_apply]
  have h₂ : P.second ^ 6 = 1 := by
    have hc : P.first * P.second = centre v := MonoidHom.ext P.central
    have hw : centre v ^ 6 = 1 := by
      ext t
      rw [MonoidHom.pow_apply,show 6 = 2 * 3 by decide,pow_mul,centre,
        Spec.ω_sq,one_pow,MonoidHom.one_apply]
    rwa [← hc,mul_pow,h₁,one_mul] at hw
  cases s
  · exact ⟨h₁,h₂⟩
  exact ⟨h₂,h₁⟩

end Level23.Adelic.Uniform.Param

open Level23.Adelic Level23.Adelic.Uniform
namespace Level23.Artin.CubicFamily

private theorem satake_sixth (m : Parameter) (p : ℕ) (hp : p.Prime)
    (hg : ¬p ∣ level m) (x y : ℂ)
    (hs : x + y = (fourier m (disc m) p : ℂ))
    (hd : x * y = nebentypus (disc m) p) : x ^ 6 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,he,_⟩ := normalized_discr m
  have hn := mt (det_zero m (disc m) p).mp hg
  rw [nebentypus_prime m he,detTerm] at hd
  rw [fourier_prime _ _ hp] at hs
  rw [detTerm] at hn
  have h := code_le m (disc m) hp
  generalize code m (disc m) p = n at *
  interval_cases n
  · norm_num at hs hd
    have h₃ : x ^ 3 = 1 := by linear_combination (x-1)*(x*hs-hd)
    rw [show 6 = 3 * 2 by decide,pow_mul,h₃,one_pow]
  · norm_num at hs hd
    have h₂ : x ^ 2 = 1 := by linear_combination x*hs-hd
    rw [show 6 = 2 * 3 by decide,pow_mul,h₂,one_pow]
  · simp at hn
  norm_num at hs hd
  have hz : (x-1)^2 = 0 := by linear_combination x*hs-hd
  rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hz),one_pow]

theorem System.inducing_sixth {m : Parameter} (h : System m) (v : Place)
    (P : @Param v (h.datum.spec v)) (s : Bool) : letI := h.datum.spec v
    (P.ordered s).1 ^ 6 = 1 ∧ (P.ordered s).2 ^ 6 = 1 := by
  let _ := h.datum.spec v
  apply P.sixth_of_uniformizer
  by_cases hv : bad v
  · rw [(P.ramified hv).1,MonoidHom.one_apply,one_pow]
  have ht := P.trace
  rw [ite_eq_right hv] at ht
  exact satake_sixth m (prime v) (Rat.HeightOneSpectrum.primesEquiv v).property hv _ _ ht
    ((P.central _).trans (h.datum.localω_prime v hv))

end Level23.Artin.CubicFamily
end
