module
public import Level23.UniSpec
public import Level23.UniPSParam

/-! Local parameters, either order, with actual conductor exponents. -/
@[expose] public section
open NumberField Polynomial
open scoped Classical
namespace Level23.Adelic.Uniform
noncomputable section
local instance factUniParameters (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

namespace Param
variable {v : Place} [Spec v] (P : Param v)
open Principal (trivialOnUnits charEuler HasExponent exponent_zero)

def ordered (s : Bool) :=
  if s then (P.second,P.first) else (P.first,P.second)

theorem second_conductor : trivialOnUnits P.second ↔ ¬bad v := by
  refine ⟨fun h hb => ?_,P.second_unit⟩
  obtain ⟨t,ht,he⟩ := Spec.ω_bad (v := v) hb
  have hh := h t ht
  rw [P.ramified hb |>.2,centre,he] at hh
  norm_num at hh

theorem exponents (s : Bool) :
    ∃ i j : ℕ, HasExponent (P.ordered s).1 i ∧ HasExponent (P.ordered s).2 j ∧
      i + j = if bad v then 1 else 0 := by
  have ha := (exponent_zero P.first).mpr P.first_unit
  have hb : HasExponent P.second (if bad v then 1 else 0) := by
    split
    · rename_i h
      constructor
      · intro t _ ht
        rw [pow_one] at ht
        exact P.second_small t (ht.trans_lt Padic.norm_p_lt_one)
      intro n hn
      by_contra! h'
      obtain rfl : n = 0 := by omega
      exact P.second_conductor.mp ((exponent_zero _).mp ⟨hn,fun k _ => Nat.zero_le k⟩) h
    · exact (exponent_zero _).mpr (P.second_unit ‹_›)
  cases s
  · exact ⟨_,_,ha,hb,zero_add _⟩
  exact ⟨_,_,hb,ha,add_zero _⟩

theorem euler (s : Bool) :
    charEuler (P.ordered s).1 * charEuler (P.ordered s).2 =
      1 - C (eigen v) * X + C (if bad v then 0 else centre v (uniformizer v)) * X ^ 2 := by
  have he : charEuler (P.ordered s).1 * charEuler (P.ordered s).2 =
      charEuler P.first * charEuler P.second := by cases s <;> simp [ordered,mul_comm]
  rw [he,charEuler,charEuler,ite_eq_left (show trivialOnUnits P.first from P.first_unit),
    P.second_conductor]
  have ht := P.trace
  by_cases hv : bad v
  · rw [ite_eq_left hv,add_zero] at ht
    simp [hv,ht]
  rw [ite_eq_right hv] at ht
  rw [ite_eq_left hv,ite_eq_right hv,← ht,← P.central,map_add,map_mul]
  ring

theorem classify (Q : Param v) :
    (P.first = Q.first ∧ P.second = Q.second) ∨
    (P.first = Q.second ∧ P.second = Q.first) := by
  by_cases hb : bad v
  · simp [(P.ramified hb).1,(P.ramified hb).2,(Q.ramified hb).1,(Q.ramified hb).2]
  have ht := P.trace.trans Q.trace.symm
  rw [ite_eq_right hb,ite_eq_right hb] at ht
  have hd := (P.central (uniformizer v)).trans (Q.central _).symm
  have he : (P.first (uniformizer v) - Q.first (uniformizer v)) *
      (P.first (uniformizer v) - Q.second (uniformizer v)) = 0 := by
    linear_combination P.first (uniformizer v) * ht - hd
  rcases mul_eq_zero.mp he with h|h
  · have hx := sub_eq_zero.mp h
    rw [hx] at ht
    exact .inl ⟨Principal.unramified_ext P.first_unit Q.first_unit hx,
      Principal.unramified_ext (P.second_unit hb) (Q.second_unit hb) (add_left_cancel ht)⟩
  have hx := sub_eq_zero.mp h
  rw [hx,add_comm (Q.first _)] at ht
  exact .inr ⟨Principal.unramified_ext P.first_unit (Q.second_unit hb) hx,
    Principal.unramified_ext (P.second_unit hb) Q.first_unit (add_left_cancel ht)⟩

end Param

namespace Datum
variable (D : Datum) (v : Place)

theorem valid : ∃ r : ℂ, ‖r‖ = 1 ∧
    r + (if prime v ∣ D.N then 0 else D.localω v (uniformizer v) / r) = D.a (prime v) := by
  have hp : (prime v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).property
  by_cases h : prime v ∣ D.N
  · exact ⟨1,norm_one,by simp [h,D.bad_value _ hp h]⟩
  simp only [ite_eq_right h,D.localω_prime v h]
  exact D.roots _ hp h

def parameter : @Param v (D.spec v) :=
  let r := (D.valid v).choose
  let hr := (D.valid v).choose_spec.1
  let A := Principal.unram v r hr
  letI := D.spec v
  { first := A
    second := { toFun := fun t => D.localω v t / A t
                map_one' := by simp
                map_mul' := fun t s => by rw [map_mul,map_mul,mul_div_mul_comm] }
    first_norm := Principal.unram_norm v r hr
    first_unit := Principal.unram_unit v r hr
    central := fun t => by
      change A t * (D.localω v t / A t) = D.localω v t
      rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by
        rw [show ‖A t‖ = 1 from Principal.unram_norm v r hr t]; exact one_ne_zero))]
    trace := by
      change A (uniformizer v) + (if bad v then 0 else
        D.localω v (uniformizer v) / A (uniformizer v)) = D.a (prime v)
      rw [show A (uniformizer v) = r from Principal.unram_prime v r hr]
      have h := (D.valid v).choose_spec.2
      change _ = D.a (prime v) at h
      by_cases hv : bad v
      · rw [ite_eq_left hv]; rwa [ite_eq_left (show prime v ∣ D.N from hv)] at h
      rw [ite_eq_right hv]; rwa [ite_eq_right (show ¬prime v ∣ D.N from hv)] at h }

end Datum
end
end Level23.Adelic.Uniform
