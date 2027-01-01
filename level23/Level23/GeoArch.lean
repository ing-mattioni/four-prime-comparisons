module
public import Level23.UniTheorem

/-! The complex conjugation on the splitting field, the absolute
representation and the two extremal Hardy vectors give the same
two-dimensional action of the component group of the real Weil group. -/
@[expose] public section
open NumberField Polynomial
open scoped ComplexConjugate Classical
namespace Level23.Artin.CubicFamily.Geom
noncomputable section
open Adelic.Uniform Adelic.Automorphic
open Adelic.Automorphic.Form (realInc)
local notation "Qbar" => AlgebraicClosure ℚ

variable (m : Parameter)

theorem conjugation_polynomial (τ : L m →+* ℂ) (c : Gal(L m/ℚ))
    (hc : ∀ x, τ (c x) = conj (τ x)) :
    (rep m c).charpoly = (Polynomial.X-1)*(Polynomial.X+1) := by
  obtain ⟨ht,hd⟩ := odd m τ c hc
  let M := (Int.castRingHom ℂ).mapMatrix (std (action m c))
  change LinearMap.trace ℂ V M.toLin' = 0 at ht
  change LinearMap.det M.toLin' = -1 at hd
  rw [Matrix.trace_toLin'_eq] at ht
  rw [LinearMap.det_toLin'] at hd
  change M.toLin'.charpoly = _
  rw [Matrix.charpoly_toLin',Matrix.charpoly_fin_two,ht,hd,map_neg,map_one,map_zero]
  ring

private theorem flip_conjugate : ∀ s : S, s ≠ 1 → s*s = 1 →
    ∃ d : S, s*d = d*CubicInduction.flip := by decide +kernel

theorem conjugation_coordinates (τ : L m →+* ℂ) (c : Gal(L m/ℚ))
    (hc : ∀ x, τ (c x) = conj (τ x)) :
    ∃ U : V ≃ₗ[ℂ] V, ∀ x, rep m c (U x) = U (exchange x) := by
  have hn : c ≠ 1 := by
    intro he
    have hh := (odd m τ c hc).2
    rw [he,map_one,map_one] at hh
    norm_num at hh
  have h₂ : c*c = 1 := by
    ext x
    apply τ.injective
    change τ (c (c x)) = τ x
    rw [hc,hc,starRingEnd_self_apply]
  obtain ⟨d,hd⟩ := flip_conjugate (action m c)
    (fun h => hn (action_injective m (h.trans (map_one _).symm))) (by rw [← map_mul,h₂,map_one])
  obtain ⟨a,ha⟩ := action_surjective m d
  let U : V ≃ₗ[ℂ] V := LinearEquiv.ofLinearMap (rep m a) (rep m a⁻¹)
    (by apply LinearMap.ext; intro x; change rep m a (rep m a⁻¹ x) = x
        rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl)
    (by apply LinearMap.ext; intro x; change rep m a⁻¹ (rep m a x) = x
        rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl)
  let r := complexStd (MonoidHom.id S)
  have he (x : V) : exchange x = r CubicInduction.flip x := by
    change complexStd perm CubicInduction.t x = _
    rw [complexStd_apply,CubicInduction.perm_t]
    rfl
  refine ⟨U,fun x => ?_⟩
  change r (action m c) (r (action m a) x) = r (action m a) (exchange x)
  rw [he,ha,← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,hd]

theorem restricted_conjugation (ι : Qbar →ₐ[ℚ] ℂ) {c : Absolute}
    (hc : ∀ x, ι (c x) = conj (ι x)) (x : L m) :
    ι (embed m (restrict m c x)) = conj (ι (embed m x)) := by
  let _ : Algebra (L m) Qbar := (embed m).toAlgebra
  exact (congrArg ι (AlgEquiv.restrictNormal_commutes c (L m) x)).trans (hc _)

theorem real_parameter (ι : Qbar →ₐ[ℚ] ℂ) {c : Absolute}
    (hc : ∀ x, ι (c x) = conj (ι x)) :
    ∃ U : V ≃ₗ[ℂ] V, ∀ w x,
      rep m (restrict m (WReal.lift c (WReal.square_conjugation ι hc) w)) (U x) =
        U (WReal.parameter w x) := by
  obtain ⟨U,hU⟩ := conjugation_coordinates m (ι.comp (embed m)).toRingHom
    (restrict m c) (restricted_conjugation m ι hc)
  refine ⟨U,fun w x => ?_⟩
  rw [WReal.parameter,WReal.lift_apply,WReal.lift_apply]
  cases WReal.component w
  · simp
  exact hU x

variable {m} (h : System m)

def ArchMatch : Prop :=
  ∀ ι : Qbar →ₐ[ℚ] ℂ, ∃ (c : Absolute) (hc : ∀ x, ι (c x) = conj (ι x))
      (U : V ≃ₗ[ℂ] V) (J : V → h.model.subspace realInc), Function.Injective J ∧
    ∀ w x, rep m (restrict m (WReal.lift c (WReal.square_conjugation ι hc) w)) (U x) =
        U (WReal.parameter w x) ∧
      h.model.subaction realInc (componentMap w) (J x) = J (WReal.parameter w x) ∧
      WReal.parameter w (WReal.parityBasis x) =
        WReal.parityBasis (fun i => (WReal.sign w)^WReal.exponent i * x i)

theorem match_infinity : ArchMatch h := by
  intro ι
  obtain ⟨c,hc,_⟩ := absolute_complex_place ι
  obtain ⟨U,hU⟩ := real_parameter m ι hc
  obtain ⟨T,⟨_,hT⟩,_⟩ := Adelic.Uniform.real_match h.datum
  refine ⟨c,hc,U,T ∘ extremal,T.injective.comp extremal_injective,fun w x =>
    ⟨hU w x,?_,WReal.parity_action w x⟩⟩
  exact (hT (componentMap w) (extremal x)).symm.trans (congrArg T (extremal_parameter w x))

end
end Level23.Artin.CubicFamily.Geom
