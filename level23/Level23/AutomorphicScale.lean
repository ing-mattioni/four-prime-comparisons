module
public import Level23.AutomorphicInfinite
public import Level23.AdelicExpansion
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
The frequency-one Whittaker functional on the cyclic representation.
Rationally scaled frequencies are obtained by translating the vector
by the rational diagonal matrix with entries q and 1.
-/
@[expose] public section

open MeasureTheory Matrix.GeneralLinearGroup
open scoped ComplexConjugate
namespace Level23.Adelic.Automorphic
noncomputable section

theorem functional_integrable (f : space) :
    Integrable (fun a => period 1 f.val a * conj (additive 1 a)) μ := by
  unfold μ
  have hc : Continuous (fun a => period 1 f.val a * conj (additive 1 a)) :=
    (period_continuous f 1).mul (continuous_star.comp (additive_continuous 1))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Whittaker functional on the orbit span for the frequency-one character. -/
def functional : space →ₗ[ℂ] ℂ where
  toFun f := ∫ a, period 1 f.val a * conj (additive 1 a) ∂μ
  map_add' f h := by
    simp only [Submodule.coe_add,map_add,Pi.add_apply,add_mul]
    exact integral_add (functional_integrable f) (functional_integrable h)
  map_smul' c f := by
    simp only [Submodule.coe_smul_of_tower,map_smul,Pi.smul_apply,smul_eq_mul,
      mul_assoc,RingHom.id_apply]
    exact integral_const_mul _ _

theorem functional_apply (f : space) :
    functional f = ∫ a, period 1 f.val a * conj (additive 1 a) ∂μ := rfl

theorem period_unipotent (f : space) (b : A) (a : CircleA) :
    period 1 (action (upperRightHom b) f).val a = period 1 f.val (a + πA b) := by
  obtain ⟨y,_,rfl⟩ := integral_representative a
  rw [← map_add,period_eval,period_eval,translate,AddChar.map_add_eq_mul,mul_one,mul_one]

theorem functional_equivariant (f : space) (b : A) :
    functional (action (upperRightHom b) f) = additive 1 (πA b) * functional f := by
  rw [functional_apply,functional_apply]
  unfold μ
  rw [← integral_add_right_eq_self (fun a =>
    period 1 f.val a * conj (additive 1 a)) (πA b), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  have he : additive 1 (πA b) * conj (additive 1 (πA b)) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_additive]
    norm_num
  rw [period_unipotent,additive_mul,map_mul]
  linear_combination -(period 1 f.val (a + πA b) * conj (additive 1 a)) * he

theorem preserves_circle (e : CircleA ≃ₜ+ CircleA) : MeasurePreserving e μ μ := by
  unfold μ
  exact AddMonoidHom.measurePreserving (f := e.toAddEquiv.toAddMonoidHom)
    e.continuous e.surjective rfl

theorem scaled_upper (q : ℚˣ) (a : A) :
    upperRightHom (inj (q : ℚ) * a) * diagonal (scale q 1) =
      diagonal (scale q 1) * upperRightHom a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonal,glMap,scale,upperRightHom_apply,inj,Matrix.mul_apply,Fin.sum_univ_two]

theorem rational_twist_explicit (q : ℚˣ) (e : CircleA ≃ₜ+ CircleA)
    (he : ∀ a : A, e (πA a) = πA (inj (q : ℚ) * a)) (f : space) :
    (∫ a, period 1 f.val a * conj (additive 1 (e a)) ∂μ) =
      functional (action (diagonal (scale q 1)) f) := by
  rw [functional_apply]
  conv_rhs => rw [← (preserves_circle e).integral_comp e.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with a
  obtain ⟨x,_,rfl⟩ := integral_representative a
  rw [he,period_eval,period_eval,translate,mul_one,mul_one,scaled_upper,rational]

theorem rational_twist (q : ℚˣ) (e : CircleA ≃ₜ+ CircleA)
    (he : ∀ a : A, e (πA a) = πA (inj (q : ℚ) * a)) (f : space) :
    ∃ g : G A, (∫ a, period 1 f.val a * conj (additive 1 (e a)) ∂μ) =
      functional (action g f) :=
  ⟨_,rational_twist_explicit q e he f⟩

end
end Level23.Adelic.Automorphic
