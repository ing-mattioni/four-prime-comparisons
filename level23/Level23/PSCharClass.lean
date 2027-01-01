module
public import Level23.PSCharBuild

/-! Classification of the two inducing characters including their ordering,
finite order, exact conductor, and agreement with the nonzero Euler roots. -/
@[expose] public section
open NumberField OMA.P_mo_398280_R1_H4
open scoped Classical
namespace Level23.Adelic.Principal
noncomputable section

local instance instPrimePSCharClass (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

variable {v : Place}

theorem char_zpow (χ : (localRing v)ˣ →* ℂ) (t : (localRing v)ˣ) (n : ℤ) :
    χ (t^n) = χ t ^ n :=
  map_zpow' χ (fun s => eq_inv_of_mul_eq_one_left
    (by rw [← map_mul,inv_mul_cancel,map_one])) t n

theorem unramified_ext {χ ψ : (localRing v)ˣ →* ℂ}
    (hχ : ∀ t : (localRing v)ˣ, ‖t.val‖ = 1 → χ t = 1)
    (hψ : ∀ t : (localRing v)ˣ, ‖t.val‖ = 1 → ψ t = 1)
    (h : χ (uniformizer v) = ψ (uniformizer v)) : χ = ψ := by
  ext t
  obtain ⟨u,n,hu,rfl⟩ := unit_zdecomposeP t
  rw [map_mul,map_mul,hχ _ hu,hψ _ hu,char_zpow,char_zpow,h]

namespace Param
variable (P : Param v)

theorem determinant :
    P.first (uniformizer v) * P.second (uniformizer v) =
      if v = place23 then 1 else Classical.character (prime v) :=
  (P.central _).trans (centre_prime v)

theorem first_ne (t : (localRing v)ˣ) : P.first t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [P.first_norm]; exact one_ne_zero)

theorem second_ne (t : (localRing v)ˣ) : P.second t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [P.second_norm]; exact one_ne_zero)

theorem satake :
    Classical.roots (prime v) =
      if v = place23 then ({1} : Multiset ℂ)
      else ({P.first (uniformizer v),P.second (uniformizer v)} : Multiset ℂ) := by
  by_cases hv : v = place23
  · subst v
    have hc : Classical.character ((23 : ℕ) : ZMod 23) = 0 := by
      change (chi23Val ((23 : ℕ) : ZMod 23) : ℂ) = _
      rw [show chi23Val ((23 : ℕ) : ZMod 23) = 0 by decide,Int.cast_zero]
    rw [ite_eq_left rfl,prime23,
      Classical.roots_pair 23 (a := 1) (b := 0) (by simp [ramified.1]) (by rw [hc,mul_zero])]
    simp [Multiset.filter_singleton]
  have ht := P.trace
  have hd := P.determinant
  rw [ite_eq_right hv] at ht hd ⊢
  rw [Classical.roots_pair _ ht.symm hd.symm]
  simp [P.first_ne,P.second_ne]

theorem ramified (Q : Param place23) : Q.first = 1 ∧ Q.second = centre place23 := by
  have ht := Q.trace
  rw [ite_eq_left rfl,add_zero,show e (prime place23) = 1 by rw [prime23,Level23.ramified.1],Int.cast_one] at ht
  have he : Q.first = 1 := unramified_ext Q.first_unit (fun _ _ => rfl) ht
  refine ⟨he,?_⟩
  ext t
  have h := Q.central t
  rw [he,MonoidHom.one_apply,one_mul] at h
  exact h

theorem second_conductor :
    (∀ t : (localRing v)ˣ, ‖t.val‖ = 1 → P.second t = 1) ↔ v ≠ place23 := by
  refine ⟨fun h hv => ?_,P.second_unit⟩
  subst v
  have he := h (-1) (by simp)
  rw [P.second_neg_one] at he
  norm_num at he

theorem ramified_conductor (Q : Param place23) :
    (∀ t : (localRing place23)ˣ, ‖t.val - 1‖ < 1 → Q.second t = 1) ∧
    ¬ (∀ t : (localRing place23)ˣ, ‖t.val‖ = 1 → Q.second t = 1) :=
  ⟨Q.second_small,fun h => Q.second_conductor.mp h rfl⟩

def swap (hv : v ≠ place23) : Param v where
  first := P.second
  second := P.first
  first_unit := P.second_unit hv
  second_unit := fun _ => P.first_unit
  second_small := fun t ht => P.first_unit t (unit_of_small v t ht)
  first_norm := P.second_norm
  second_norm := P.first_norm
  central t := (mul_comm _ _).trans (P.central t)
  trace := by rw [← P.trace,ite_eq_right hv,ite_eq_right hv,add_comm]
  first_lc := P.second_lc
  second_lc := P.first_lc

theorem classification (Q : Param v) :
    (P.first = Q.first ∧ P.second = Q.second) ∨
    (v ≠ place23 ∧ P.first = Q.second ∧ P.second = Q.first) := by
  by_cases hv : v = place23
  · subst v
    exact .inl ⟨P.ramified.1.trans Q.ramified.1.symm,P.ramified.2.trans Q.ramified.2.symm⟩
  have he := P.satake.symm.trans Q.satake
  rw [ite_eq_right hv,ite_eq_right hv] at he
  have hc : P.first (uniformizer v) ∈ ({Q.first (uniformizer v),Q.second (uniformizer v)} :
      Multiset ℂ) := he ▸ Multiset.mem_cons_self _ _
  have hs := P.trace.trans Q.trace.symm
  rw [ite_eq_right hv,ite_eq_right hv] at hs
  rcases (show P.first (uniformizer v) = Q.first (uniformizer v) ∨
      P.first (uniformizer v) = Q.second (uniformizer v) by simpa using hc) with h|h
  · rw [h] at hs
    exact .inl ⟨unramified_ext P.first_unit Q.first_unit h,
      unramified_ext (P.second_unit hv) (Q.second_unit hv) (add_left_cancel hs)⟩
  rw [h,add_comm (Q.first _)] at hs
  exact .inr ⟨hv,unramified_ext P.first_unit (Q.second_unit hv) h,
    unramified_ext (P.second_unit hv) Q.first_unit (add_left_cancel hs)⟩

theorem sixth : P.first ^ 6 = 1 ∧ P.second ^ 6 = 1 := by
  by_cases hv : v = place23
  · subst v
    rw [P.ramified.1,P.ramified.2,one_pow]
    refine ⟨rfl,?_⟩
    ext t
    rw [MonoidHom.pow_apply,show 6 = 2 * 3 by decide,pow_mul]
    have h : centre place23 t ^ 2 = 1 :=
      omega_square (IdeleClassGroup.ofAdicCompletion ℤ ℚ place23 (fromPadic place23 t))
    rw [h,one_pow,MonoidHom.one_apply]
  have h := (Classical.algebraic _ (Rat.HeightOneSpectrum.primesEquiv v).property).1
  rw [P.satake,ite_eq_right hv] at h
  constructor
  · apply unramified_ext (fun t ht => by rw [MonoidHom.pow_apply,P.first_unit t ht,one_pow])
      (fun _ _ => rfl)
    rw [MonoidHom.pow_apply]
    exact h _ (by simp)
  apply unramified_ext (fun t ht => by rw [MonoidHom.pow_apply,P.second_unit hv t ht,one_pow])
    (fun _ _ => rfl)
  rw [MonoidHom.pow_apply]
  exact h _ (by simp)

end Param
end
end Level23.Adelic.Principal
