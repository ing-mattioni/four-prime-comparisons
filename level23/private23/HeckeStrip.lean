import Level23.IdelicProduct
import HAProof

/-! Local identification of the external Hecke theorem for all ordinary
ideal-class characters. -/
open NumberField IsDedekindDomain
open scoped Classical
namespace Level23.Idelic
noncomputable section

variable {F : Type} [Field F] [NumberField F] (c : ClassGroup (𝓞 F) →* ℂ)

def externalCharacter : HA34.OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeCharacter F :=
  HA34.OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeCharacter.mk (liftCharacter F c)
    (liftCharacter_principal F c) (by
      refine ⟨Nat.card (ClassGroup (𝓞 F)),Nat.card_pos, fun x => ?_⟩
      change c (toClass F x) ^ _ = 1
      rw [← map_pow,pow_card_eq_one',map_one])

theorem external_unramified (U : Place F) :
    HA34.OAI.NumberTheory.ExtendedRiemannHypothesis.IsUnramifiedAt (externalCharacter c) U := by
  intro x hx
  change c (toClass F (IdeleGroup.ofAdicCompletion (𝓞 F) F U x)) = 1
  rw [toClass_local, hx,WithZero.log_one,neg_zero,zpow_zero,map_one]

def Factors (U : Place F) (s : ℂ) : ℂ :=
  1 - c (ClassGroup.mk0 (prime F U)) * (U.asIdeal.absNorm : ℂ) ^ (-s)

theorem identify {D : Place F → ℂ → ℂ}
    (h : HA34.OAI.NumberTheory.ExtendedRiemannHypothesis.HasHeckeEulerFactors (externalCharacter c) D) :
    D = Factors c := by
  refine HA34.OAI.NumberTheory.ExtendedRiemannHypothesis.HasHeckeEulerFactors.rec
    (motive := fun _ => D = Factors c) ?_ h
  intro hx he
  funext U s
  obtain ⟨x,hx⟩ := hx U
  have hh := he U x hx s
  erw [ite_eq_left (external_unramified c U)] at hh
  refine hh.trans ?_
  change 1 - c (toClass F (IdeleGroup.ofAdicCompletion (𝓞 F) F U x)) * _ = _
  rw [toClass_local, hx,WithZero.log_exp,neg_neg,zpow_one]
  rfl

def Strip : Prop :=
  ∀ S : Finset (Place F), ∃ L : ℂ → ℂ, MeromorphicNFOn L Set.univ ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun v => if v ∈ S then 1 else (Factors c v s)⁻¹) (L s)) ∧
    (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s) ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 → L s = 0 → s.re = 1/2)

theorem hecke_strip : Strip c := by
  obtain ⟨D,hD,hL⟩ := HA34.OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction F (externalCharacter c)
  have he := identify c hD
  subst D
  intro S
  obtain ⟨L,hf,ha,hz⟩ := hL S
  refine ⟨L,?_⟩
  refine HA34.OAI.NumberTheory.ExtendedRiemannHypothesis.IsLFunction.rec (motive := fun _ => ?_) ?_ hf
  exact fun a b d => ⟨a,b,d,ha,fun s hs ht hzero => by
    by_contra hn
    exact (hz s hs ht hn).2 hzero⟩

end
end Level23.Idelic
