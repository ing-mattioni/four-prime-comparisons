module
public import Level23.UniPSProfile

/-! Converse to the local comparison. An abstract model on all smooth
vectors recovers the unordered inducing pair directly from the action
on the newvector. The central and Euler identities are conclusions. -/
@[expose] public section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
namespace Level23.Adelic.Uniform
noncomputable section

open Principal (Mat sections normalizedInduction LocalChar trivialOnUnits charEuler)
open Orbit (sqrtP)

variable {v : Place} [Spec v] (P : Param v) {χ ψ : LocalChar v}

private theorem Param.recover_order (hc : ∀ t, χ t * ψ t = centre v t)
    (hu : trivialOnUnits χ)
    (ht : χ (uniformizer v) + (if bad v then 0 else ψ (uniformizer v)) = eigen v) :
    ∃ s, (χ,ψ) = P.ordered s := by
  apply (P.recognize_iff _ _).mp
  refine ⟨hc,?_⟩
  have hψ : trivialOnUnits ψ ↔ ¬bad v := by
    constructor
    · intro h hv
      obtain ⟨t,hn,he⟩ := Spec.ω_bad (v := v) hv
      have hh := hc t
      rw [hu t hn,h t hn,centre,he] at hh
      norm_num at hh
    intro hv t hn
    have hh := hc t
    rw [hu t hn,one_mul,centre,Spec.ω_good hv t hn] at hh
    exact hh
  rw [charEuler,charEuler,ite_eq_left hu,hψ]
  by_cases hv : bad v
  · rw [ite_eq_left hv,add_zero] at ht
    simp [hv,ht]
  rw [ite_eq_right hv] at ht
  rw [ite_eq_left hv,ite_eq_right hv,← ht,← hc,map_add,map_mul]
  ring

theorem Param.ordered_of_section (f : sections χ ψ) (hn : f ≠ 0)
    (hk : ∀ g k, k ∈ levelP v → f.val (g*k) = f.val g)
    (hc : ∀ t g, f.val (g * scalar2 t) = centre v t * f.val g)
    (he : ∀ g, ∑ i : Ixp v, f.val (g * primeShift v i) = sqrtP v * eigen v * f.val g) :
    ∃ s, (χ,ψ) = P.ordered s := by
  have h := NewSection.central f hn hc
  by_cases h₁ : f.val 1 = 0
  · obtain ⟨hw,hv⟩ := NewSection.opposite_support f hk hn h₁
    obtain ⟨s,hs⟩ := P.recover_order (fun t => (mul_comm _ _).trans (h t))
      (NewSection.unramified_second f hk hw) (NewSection.trace_second f hk he h₁ hw hv)
    refine ⟨!s,?_⟩
    exact (congrArg Prod.swap hs).trans (by cases s <;> rfl)
  exact P.recover_order h (NewSection.unramified_first f hk h₁)
    (NewSection.trace_first f he h₁)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ρ : Mat v →* (E ≃ₗᵢ[ℂ] E)}

theorem SmoothModel.ordered_of_newvector (h : SmoothModel ρ χ ψ) (x : E) (hn : x ≠ 0)
    (hk : ∀ k ∈ levelP v, ρ k x = x) (hc : ∀ t, ρ (scalar2 t) x = centre v t • x)
    (he : ∑ i : Ixp v, ρ (primeShift v i) x = (sqrtP v * eigen v) • x) :
    ∃ s, (χ,ψ) = P.ordered s := by
  obtain ⟨j,hj,_,hjg,hs⟩ := h
  obtain ⟨f,rfl⟩ := (hs x).mp ⟨levelP v,levelP_open v,hk⟩
  refine P.ordered_of_section f (fun e => hn (by rw [e,map_zero])) ?_ ?_ ?_
  · intro g k hK
    have hf : normalizedInduction χ ψ k f = f := hj ((hjg k f).symm.trans (hk k hK))
    exact congrFun (congrArg Subtype.val hf) g
  · intro t g
    have hf : normalizedInduction χ ψ (scalar2 t) f = centre v t • f := by
      apply hj
      rw [← hjg,hc,map_smul]
    exact congrFun (congrArg Subtype.val hf) g
  · intro g
    have hf : ∑ i : Ixp v, normalizedInduction χ ψ (primeShift v i) f =
        (sqrtP v * eigen v) • f := by
      apply hj
      rw [map_sum,map_smul,← he]
      exact Finset.sum_congr rfl fun _ _ => (hjg _ _).symm
    have ha := congrFun (congrArg Subtype.val hf) g
    rw [Submodule.coe_sum,Finset.sum_apply] at ha
    exact ha

variable (ρ : Mat v →* (E ≃ₗᵢ[ℂ] E)) (U : P.H ≃ₗᵢ[ℂ] E)
  (he : ∀ g x, U (P.π g x) = ρ g (U x))

include he in
theorem Param.smoothModel_iff (χ ψ : LocalChar v) :
    SmoothModel ρ χ ψ ↔ ∃ s, (χ,ψ) = P.ordered s := by
  constructor
  · intro h
    refine h.ordered_of_newvector P (U P.unit) ?_ ?_ ?_ ?_
    · exact norm_ne_zero_iff.mp (by rw [U.norm_map,P.norm_unit]; exact one_ne_zero)
    · intro k hk
      rw [← he,P.act_level k hk]
    · intro t
      rw [← he,P.act_center,map_smul]
    simp_rw [← he]
    rw [← map_sum,P.eigenvector,map_smul]
    rfl
  rintro ⟨s,h⟩
  have hχ : χ = (P.ordered s).1 := congrArg Prod.fst h
  have hψ : ψ = (P.ordered s).2 := congrArg Prod.snd h
  rw [hχ,hψ]
  exact P.transport ρ U he s

include he in
theorem Param.smoothModel_iff_euler (χ ψ : LocalChar v) :
    SmoothModel ρ χ ψ ↔ ((∀ t, χ t * ψ t = centre v t) ∧ charEuler χ * charEuler ψ =
      1 - C (eigen v) * X + C (if bad v then 0 else centre v (uniformizer v)) * X ^ 2) :=
  (P.smoothModel_iff ρ U he χ ψ).trans (P.recognize_iff χ ψ).symm

end
end Level23.Adelic.Uniform
