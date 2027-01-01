module
public import Level23.UniDistinct
public import Level23.UniNew
public import Level23.UniPSConverse

/-! All inducing pairs on the actual finite components. SmoothModel
does not assume the central or Euler identity, or even that either of
the supplied characters is locally constant. -/
@[expose] public section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
namespace Level23.Adelic.Uniform.Form
open Principal (LocalChar trivialOnUnits)
variable {D : Datum} (B : Form D) (v : Place)

abbrev HasModel (χ ψ : LocalChar v) := SmoothModel (B.subaction (embedP v)) χ ψ

theorem all_orders (P : @Param v (D.spec v)) (χ ψ : LocalChar v) :
    letI := D.spec v
    B.HasModel v χ ψ ↔ ∃ s, (χ,ψ) = P.ordered s := by
  let _ := D.spec v
  obtain ⟨U,⟨_,hu⟩,_⟩ := B.finite_match v P
  exact P.smoothModel_iff _ U hu χ ψ

theorem bad_models (hv : prime v ∣ D.N) (χ ψ : LocalChar v) :
    B.HasModel v χ ψ ↔ (χ = 1 ∧ ψ = D.localω v) ∨ (χ = D.localω v ∧ ψ = 1) := by
  let _ := D.spec v
  let P := D.parameter v
  obtain ⟨h₁,h₂⟩ := P.ramified hv
  rw [B.all_orders v P]
  simp only [Bool.exists_bool,Param.ordered,Bool.false_eq_true,ite_false,ite_true,
    h₁,h₂,Prod.mk.injEq]
  rfl

theorem good_models (hv : ¬prime v ∣ D.N) (χ ψ : LocalChar v) :
    B.HasModel v χ ψ ↔
      trivialOnUnits χ ∧ trivialOnUnits ψ ∧
      χ (uniformizer v) + ψ (uniformizer v) = D.a (prime v) ∧
      χ (uniformizer v) * ψ (uniformizer v) = D.χ (prime v) := by
  let _ := D.spec v
  let P := D.parameter v
  have hb : ¬bad v := hv
  have ht := P.trace
  rw [ite_eq_right hb] at ht
  have hd := (P.central (uniformizer v)).trans (D.localω_prime v hv)
  rw [B.all_orders v P]
  constructor
  · rintro ⟨s,e⟩
    cases s
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (χ,ψ) = (P.first,P.second) from e)
      exact ⟨P.first_unit,P.second_unit hb,ht,hd⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (χ,ψ) = (P.second,P.first) from e)
    exact ⟨P.second_unit hb,P.first_unit,(add_comm _ _).trans ht,(mul_comm _ _).trans hd⟩
  rintro ⟨hχ,hψ,ha,hδ⟩
  apply (P.recognize_iff _ _).mp
  have hc : χ * ψ = centre v := by
    apply Principal.unramified_ext
    · intro t h
      rw [MonoidHom.mul_apply,hχ t h,hψ t h,one_mul]
    · exact Spec.ω_good hb
    exact hδ.trans (D.localω_prime v hv).symm
  refine ⟨fun t => DFunLike.congr_fun hc t,?_⟩
  rw [Principal.charEuler,Principal.charEuler,ite_eq_left hχ,ite_eq_left hψ,ite_eq_right hb]
  rw [show eigen v = _ from ha.symm, show centre v (uniformizer v) = _ from
    (D.localω_prime v hv).trans hδ.symm,map_add,map_mul]
  ring

end Level23.Adelic.Uniform.Form

open Level23.Adelic Level23.Adelic.Uniform
open Level23.Adelic.Principal (LocalChar charEuler HasExponent)
namespace Level23.Artin.CubicFamily
local instance factUniClassification (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩
variable {m : Parameter} (h : System m) (v : Place) (χ ψ : LocalChar v)

theorem System.all_models :
    h.model.HasModel v χ ψ ↔ (∀ t, χ t * ψ t = h.datum.localω v t) ∧
      charEuler χ * charEuler ψ =
        (explicitEuler m (disc m) (prime v)).map (Int.castRingHom ℂ) := by
  let _ := h.datum.spec v
  let P := h.datum.parameter v
  exact (h.model.all_orders v P χ ψ).trans (h.recognize_iff v P χ ψ).symm

theorem System.all_finite (hm : h.model.HasModel v χ ψ) :
    IsLocallyConstant χ ∧ IsLocallyConstant ψ ∧ χ ^ 6 = 1 ∧ ψ ^ 6 = 1 := by
  let _ := h.datum.spec v
  let P := h.datum.parameter v
  obtain ⟨s,he⟩ := (h.model.all_orders v P χ ψ).mp hm
  obtain ⟨hχ,hψ⟩ := Prod.mk.inj he
  rw [hχ,hψ]
  exact ⟨(P.ordered_lc s).1,(P.ordered_lc s).2,h.inducing_sixth v P s⟩

theorem System.model_conductor (hm : h.model.HasModel v χ ψ)
    (Q : Ideal (𝓞 (L m))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {((prime v) : ℤ)})] :
    ∃ i j : ℕ, HasExponent χ i ∧ HasExponent ψ j ∧
      ((i+j : ℕ) : ℚ) = artinExponent (rep m) Q ∧
      ∀ n : ℕ, h.model.HasVector v n ↔ i+j ≤ n := by
  let _ := h.datum.spec v
  let P := h.datum.parameter v
  obtain ⟨s,he⟩ := (h.model.all_orders v P χ ψ).mp hm
  obtain ⟨hχ,hψ⟩ := Prod.mk.inj he
  rw [hχ,hψ]
  obtain ⟨i,j,hi,hj,he⟩ := P.exponents s
  rw [h.datum.level_exponent] at he
  refine ⟨i,j,hi,hj,?_,fun n => by rw [he]; exact h.model.conductor v n⟩
  rw [he]
  exact (h.arithmetic.conductor.2 (prime v) Q).2

end Level23.Artin.CubicFamily
end
