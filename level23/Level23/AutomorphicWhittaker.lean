module
public import Level23.AdelicSeparation
public import Level23.AdelicDensity
public import Level23.AdelicFrequencies
public import Level23.AdelicWhittaker
public import Level23.AutomorphicScale

/-!
A faithful Whittaker model for the entire cyclic space of cusp functions.
Fourier uniqueness and rational changes of scale turn vanishing of the first
Whittaker coefficient of all right translates into vanishing of the vector.
-/
@[expose] public section
open MeasureTheory Matrix.GeneralLinearGroup UpperHalfPlane
open scoped ComplexConjugate
namespace Level23.Adelic.Automorphic
noncomputable section

def model : space →ₗ[ℂ] (G A → ℂ) where
  toFun f x := functional (action x f)
  map_add' f g := by funext x; simp
  map_smul' c f := by funext x; simp

theorem model_apply (f : space) (x : G A) : model f x = functional (action x f) := rfl

theorem model_right (g : G A) (f : space) :
    model (action g f) = regular g (model f) := by
  funext x
  change functional (action x (action g f)) = functional (action (x*g) f)
  rw [map_mul]; rfl

theorem model_unipotent (f : space) (x : G A) (b : A) :
    model f (upperRightHom b * x) = additive 1 (πA b) * model f x := by
  rw [model_apply,map_mul]
  exact functional_equivariant (action x f) b

theorem frequency_scale (q : ℚˣ) (a : CircleA) :
    frequency q a = additive 1 (scaleA q a) := by
  obtain ⟨x,_,rfl⟩ := integral_representative a
  rw [frequency_apply,scale_apply]

theorem frequency_separates {a b : CircleA} (h : a ≠ b) :
    ∃ q, frequency q a ≠ frequency q b := by
  obtain ⟨q,hq⟩ := scaled_separates h
  exact ⟨q,by rwa [frequency_scale,frequency_scale]⟩

theorem zero_period (f : space) (hf : model f = 0) : period 1 f.val = 0 := by
  apply separating_fourier frequency frequency_cont frequency_zero frequency_mul
    frequency_conj frequency_separates _ (period_continuous f 1)
  intro q
  by_cases h : q = 0
  · subst q
    simp_rw [frequency_zero,map_one,mul_one]
    exact cusp f 1
  let r := Units.mk0 q h
  change (∫ a, period 1 f.val a * conj (frequency r a) ∂μ) = 0
  simp_rw [frequency_scale]
  rw [rational_twist_explicit r (scaleA r) (scale_apply r)]
  exact congrFun hf _

theorem model_injective : Function.Injective model := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply Subtype.ext
  funext x
  have he := zero_period (action x f) (by rw [model_right,hf,map_zero])
  have h := congrFun he (πA 0)
  rw [period_eval,translate] at h
  simpa using h

theorem model_generator (x : G A) : model generator x = fourier 1 x := by
  rw [model_apply,functional_apply]
  change (∫ a, period 1 (regular x lift) a * conj (additive 1 a) ∂μ) = _
  rw [period_translate,one_mul]
  rfl

end
end Level23.Adelic.Automorphic
