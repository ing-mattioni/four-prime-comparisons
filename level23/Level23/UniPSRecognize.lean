module
public import Level23.UniParameters

/-! Recognition of the unordered pair from its central character and local
Euler polynomial. No continuity, conductor or norm hypothesis is imposed
on the candidate characters. -/
@[expose] public section
open NumberField Polynomial
open scoped Classical
namespace Level23.Adelic.Uniform
noncomputable section

open Principal (trivialOnUnits charEuler unramified_ext)

namespace Param
variable {v : Place} [Spec v] (P : Param v)

private theorem first_root :
    (charEuler P.first).eval (P.first ((uniformizer v)⁻¹)) = 0 := by
  rw [charEuler,ite_eq_left (show trivialOnUnits P.first from P.first_unit),
    eval_sub,eval_one,eval_mul,eval_C,eval_X,← map_mul,mul_inv_cancel,map_one,sub_self]

private theorem first_of_root (χ : (localRing v)ˣ →* ℂ)
    (h : (charEuler χ).eval (P.first ((uniformizer v)⁻¹)) = 0) : χ = P.first := by
  by_cases hu : trivialOnUnits χ
  · rw [charEuler,ite_eq_left hu,eval_sub,eval_one,eval_mul,eval_C,eval_X] at h
    apply unramified_ext hu P.first_unit
    have hh := sub_eq_zero.mp h
    have he := congrArg (· * P.first (uniformizer v)) hh
    rwa [one_mul,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one,eq_comm] at he
  rw [charEuler,ite_eq_right hu,eval_one] at h
  exact False.elim (one_ne_zero h)

private theorem second_of_central (ψ : (localRing v)ˣ →* ℂ)
    (h : ∀ t, P.first t * ψ t = centre v t) : ψ = P.second := by
  ext t
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [P.first_norm]; exact one_ne_zero))
    ((h t).trans (P.central t).symm)

/-- Evaluating at the inverse Satake parameter picks one unramified
character, even at a double root. The central character fixes the other. -/
theorem recognize (χ ψ : (localRing v)ˣ →* ℂ)
    (hc : ∀ t, χ t * ψ t = centre v t)
    (he : charEuler χ * charEuler ψ =
      1 - C (eigen v) * X + C (if bad v then 0 else centre v (uniformizer v)) * X ^ 2) :
    (χ = P.first ∧ ψ = P.second) ∨ (χ = P.second ∧ ψ = P.first) := by
  have hp : charEuler χ * charEuler ψ = charEuler P.first * charEuler P.second :=
    he.trans (P.euler false).symm
  have hr := congrArg (eval (P.first ((uniformizer v)⁻¹))) hp
  rw [eval_mul,eval_mul,P.first_root,zero_mul] at hr
  rcases mul_eq_zero.mp hr with h | h
  · obtain rfl := P.first_of_root χ h
    exact .inl ⟨rfl,P.second_of_central _ hc⟩
  obtain rfl := P.first_of_root ψ h
  exact .inr ⟨P.second_of_central _ (fun t => (mul_comm _ _).trans (hc t)),rfl⟩

theorem recognize_iff (χ ψ : (localRing v)ˣ →* ℂ) :
    ((∀ t, χ t * ψ t = centre v t) ∧ charEuler χ * charEuler ψ =
      1 - C (eigen v) * X + C (if bad v then 0 else centre v (uniformizer v)) * X ^ 2) ↔
      ∃ s, (χ,ψ) = P.ordered s := by
  constructor
  · rintro ⟨hc,he⟩
    rcases P.recognize χ ψ hc he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨false,rfl⟩
    exact ⟨true,rfl⟩
  rintro ⟨s,h⟩
  have hχ := congrArg Prod.fst h
  have hψ := congrArg Prod.snd h
  change χ = _ at hχ
  change ψ = _ at hψ
  rw [hχ,hψ]
  refine ⟨fun t => ?_,P.euler s⟩
  cases s
  · exact P.central t
  exact (mul_comm _ _).trans (P.central t)

end Param
end
end Level23.Adelic.Uniform
