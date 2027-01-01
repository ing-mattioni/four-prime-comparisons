module
public import Level23.UniLocal

/-! Normalized induction parameters at squarefree level. In the first
ordering the character in the first position is always unramified. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section

structure Param (v : Place) [Spec v] where
  first : (localRing v)ˣ →* ℂ
  second : (localRing v)ˣ →* ℂ
  first_unit : ∀ t : (localRing v)ˣ, ‖t.val‖ = 1 → first t = 1
  first_norm : ∀ t, ‖first t‖ = 1
  central : ∀ t, first t * second t = centre v t
  trace : first (uniformizer v) + (if bad v then 0 else second (uniformizer v)) = eigen v

variable {v : Place} [Spec v]
namespace Param
variable (P : Param v)

theorem second_norm (t : (localRing v)ˣ) : ‖P.second t‖ = 1 := by
  have he := congrArg norm (P.central t)
  rw [norm_mul,P.first_norm,one_mul,centre,Spec.ω_norm] at he
  exact he

theorem second_unit (hv : ¬bad v) (t : (localRing v)ˣ) (ht : ‖t.val‖ = 1) :
    P.second t = 1 := by
  have he := P.central t
  rw [P.first_unit t ht,one_mul,centre,Spec.ω_good hv t ht] at he
  exact he

theorem second_small (t : (localRing v)ˣ) (ht : ‖t.val - 1‖ < 1) :
    P.second t = 1 := by
  have he := P.central t
  rw [P.first_unit t (Principal.unit_of_small v t ht),one_mul,centre,Spec.ω_small t ht] at he
  exact he

theorem ramified (hv : bad v) : P.first = 1 ∧ P.second = centre v := by
  have ht := P.trace
  rw [ite_eq_left hv,add_zero,eigen,Spec.a_bad hv] at ht
  have he : P.first = 1 := Principal.unramified_ext P.first_unit (fun _ _ => rfl) ht
  refine ⟨he,?_⟩
  ext t
  have h := P.central t
  rw [he,MonoidHom.one_apply,one_mul] at h
  exact h

def swap (hv : ¬bad v) : Param v where
  first := P.second
  second := P.first
  first_unit := P.second_unit hv
  first_norm := P.second_norm
  central t := (mul_comm _ _).trans (P.central t)
  trace := by rw [← P.trace,ite_eq_right hv,ite_eq_right hv,add_comm]

end Param
end
end Level23.Adelic.Uniform
