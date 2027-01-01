module
public import Level23.PSRepresentation
public import Level23.PSCharClass

/-! Reversing the order of the characters at 23. Multiplication by
ω(det g) gives a self-inverse linear isometry onto the opposite smooth
model and twists its action by the quadratic determinant character. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance reverseFact (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

def reverseFactor (b : Mat place23) : ℂ :=
  evalChar (centre place23) (b 0 0) *
    evalChar (1 : (localRing place23)ˣ →* ℂ) (b 1 1) *
      ((Real.sqrt ‖b 0 0‖ : ℂ) / (Real.sqrt ‖b 1 1‖ : ℂ))

def reverseSmooth : Submodule ℂ (Mat place23 → ℂ) where
  carrier := {f | IsLocallyConstant f ∧ ∀ b : Mat place23, b 1 0 = 0 →
    ∀ g, f (b*g) = reverseFactor b * f g}
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,k⟩
    exact ⟨hf.comp₂ hg (· + ·),fun b hb x => by simp [h b hb,k b hb,mul_add]⟩
  zero_mem' := ⟨IsLocallyConstant.const _,by simp⟩
  smul_mem' := by
    rintro c f ⟨hf,h⟩
    exact ⟨hf.comp (c * ·),fun b hb x => by simp [h b hb,mul_left_comm]⟩

def reverseTranslate (g : Mat place23) : reverseSmooth →ₗ[ℂ] reverseSmooth where
  toFun f := ⟨fun x => f.val (x*g), by
    refine ⟨f.property.1.comp_continuous (continuous_id.mul (continuous_const (y := g))),?_⟩
    intro b hb x
    dsimp only
    rw [mul_assoc,f.property.2 b hb]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def reversePair (f h : reverseSmooth) : ℂ :=
  avgK place23 (fun k => conj (f.val k) * h.val k)

theorem centre_mul_self (v : Place) (t : (localRing v)ˣ) : centre v t * centre v t = 1 := by
  rw [← sq]
  exact omega_square (IdeleClassGroup.ofAdicCompletion ℤ ℚ v (fromPadic v t))

theorem reverse_lc : IsLocallyConstant (fun x : Mat place23 => centre place23 x.det) :=
  (smooth_of_small place23 _ (centre_small place23)).comp_continuous
    (by fun_prop : Continuous (fun x : Mat place23 => x.det))

namespace Param

variable (P : Param place23)

theorem reverse_factor (b : Mat place23) (hb : b 1 0 = 0) :
    reverseFactor b = centre place23 b.det * P.factor b := by
  have he : b.det = Units.mk0 _ (diag_ne hb).1 * Units.mk0 _ (diag_ne hb).2 := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,hb,mul_zero,sub_zero]
    rfl
  rw [reverseFactor,factor,P.ramified.1,P.ramified.2,he,map_mul]
  simp only [evalChar,dite_eq_left (diag_ne hb).1,dite_eq_left (diag_ne hb).2,
    MonoidHom.one_apply,one_mul,mul_one]
  rw [mul_assoc,← mul_assoc (centre place23 (Units.mk0 _ (diag_ne hb).2)),centre_mul_self,one_mul]

theorem reverse_factor' (b : Mat place23) (hb : b 1 0 = 0) :
    centre place23 b.det * reverseFactor b = P.factor b := by
  rw [P.reverse_factor b hb,← mul_assoc,centre_mul_self,one_mul]

def reverseEquiv : reverseSmooth ≃ₗ[ℂ] P.smooth where
  toFun f := ⟨fun g => centre place23 g.det * f.val g, by
    refine ⟨reverse_lc.mul f.property.1,?_⟩
    intro b hb g
    dsimp only
    rw [map_mul,map_mul,f.property.2 b hb,← P.reverse_factor' b hb]
    ring⟩
  invFun f := ⟨fun g => centre place23 g.det * f.val g, by
    refine ⟨reverse_lc.mul f.property.1,?_⟩
    intro b hb g
    dsimp only
    rw [map_mul,map_mul,f.property.2 b hb,P.reverse_factor b hb]
    ring⟩
  left_inv f := by
    apply Subtype.ext
    funext g
    change centre place23 g.det * (centre place23 g.det * f.val g) = f.val g
    rw [← mul_assoc,centre_mul_self,one_mul]
  right_inv f := by
    apply Subtype.ext
    funext g
    change centre place23 g.det * (centre place23 g.det * f.val g) = f.val g
    rw [← mul_assoc,centre_mul_self,one_mul]
  map_add' f h := Subtype.ext (funext fun g => mul_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun g => mul_left_comm _ c _)

theorem reverseEquiv_apply (f : reverseSmooth) (g : Mat place23) :
    (P.reverseEquiv f).val g = centre place23 g.det * f.val g := rfl

theorem reverse_isometry (f h : reverseSmooth) :
    P.pair (P.reverseEquiv f) (P.reverseEquiv h) = reversePair f h := by
  unfold pair reversePair
  apply congrArg
  funext g
  have he : centre place23 g.det * conj (centre place23 g.det) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,centre_norm,one_pow,Complex.ofReal_one]
  rw [P.reverseEquiv_apply,P.reverseEquiv_apply,map_mul]
  calc
    _ = centre place23 g.det * conj (centre place23 g.det) *
        (conj (f.val g) * h.val g) := by ring
    _ = _ := by rw [he,one_mul]

theorem reverse_intertwines (g : Mat place23) (f : reverseSmooth) :
    P.reverseEquiv (reverseTranslate g f) = centre place23 g.det • P.translate g (P.reverseEquiv f) := by
  apply Subtype.ext
  funext x
  change centre place23 x.det * f.val (x*g) =
    centre place23 g.det * (centre place23 (x*g).det * f.val (x*g))
  rw [map_mul,map_mul,mul_comm (centre place23 x.det) (centre place23 g.det),mul_assoc,
    ← mul_assoc,centre_mul_self,one_mul]

end Param
end
end Level23.Adelic.Principal
