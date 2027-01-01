module
public import Level23.UniPSSmooth

/-! The pullback by the quadratic determinant character preserves the compact integral and reverses the two inducing characters at every bad prime. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section
open Principal (Mat diag_ne tri_mul tri_inv tri_diag evalChar evalChar_mul evalChar_coe
  avgK avg_conj avg_add avg_smul avg_pos avg_nonneg avg_invariant integral_cell up down big_chart
  ball_cyclic finite_cells)

local instance factUniPSReverse (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place} [Spec v]

open Principal (multiplier compactInner sections normalizedInduction)

theorem centre_mul_self (v : Place) [Spec v] (t : (localRing v)ˣ) :
    centre v t * centre v t = 1 := by rw [← sq,centre,Spec.ω_sq]

theorem reverse_lc : IsLocallyConstant (fun x : Mat v => centre v x.det) :=
  (Principal.smooth_of_small v _ (Spec.ω_small (v := v))).comp_continuous
    (by fun_prop : Continuous (fun x : Mat v => x.det))

namespace Param
variable (P : Param v) (hv : bad v)

include hv in
theorem reverse_factor (b : Mat v) (hb : b 1 0 = 0) :
    multiplier P.second P.first b = centre v b.det * multiplier P.first P.second b := by
  have he : b.det = Units.mk0 _ (diag_ne hb).1 * Units.mk0 _ (diag_ne hb).2 := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,hb,mul_zero,sub_zero]
    rfl
  rw [multiplier,multiplier,(P.ramified hv).1,(P.ramified hv).2,he,map_mul]
  simp only [evalChar,dite_eq_left (diag_ne hb).1,dite_eq_left (diag_ne hb).2,
    MonoidHom.one_apply,one_mul,mul_one]
  rw [mul_assoc,← mul_assoc (centre v (Units.mk0 _ (diag_ne hb).2)),centre_mul_self,one_mul]

include hv in
theorem reverse_factor' (b : Mat v) (hb : b 1 0 = 0) :
    centre v b.det * multiplier P.second P.first b = multiplier P.first P.second b := by
  rw [P.reverse_factor hv b hb,← mul_assoc,centre_mul_self,one_mul]

def reverseEquiv (hv : bad v) : sections P.second P.first ≃ₗ[ℂ] P.smooth where
  toFun f := ⟨fun g => centre v g.det * f.val g, by
    refine ⟨reverse_lc.mul f.property.1,?_⟩
    intro b hb g
    dsimp only
    rw [map_mul,map_mul,f.property.2 b hb,← P.reverse_factor' hv b hb]
    ring⟩
  invFun f := ⟨fun g => centre v g.det * f.val g, by
    refine ⟨reverse_lc.mul f.property.1,?_⟩
    intro b hb g
    dsimp only
    rw [map_mul,map_mul,f.property.2 b hb,P.reverse_factor hv b hb]
    ring⟩
  left_inv f := by
    apply Subtype.ext
    funext g
    change centre v g.det * (centre v g.det * f.val g) = f.val g
    rw [← mul_assoc,centre_mul_self,one_mul]
  right_inv f := by
    apply Subtype.ext
    funext g
    change centre v g.det * (centre v g.det * f.val g) = f.val g
    rw [← mul_assoc,centre_mul_self,one_mul]
  map_add' f h := Subtype.ext (funext fun g => mul_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun g => mul_left_comm _ c _)

theorem reverseEquiv_apply (f : sections P.second P.first) (g : Mat v) :
    (P.reverseEquiv hv f).val g = centre v g.det * f.val g := rfl

theorem reverse_isometry (f h : sections P.second P.first) :
    P.pair (P.reverseEquiv hv f) (P.reverseEquiv hv h) = compactInner P.second P.first f h := by
  unfold pair compactInner
  apply congrArg
  funext g
  have he : centre v g.det * conj (centre v g.det) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,centre,Spec.ω_norm,one_pow,Complex.ofReal_one]
  rw [P.reverseEquiv_apply,P.reverseEquiv_apply,map_mul]
  calc
    _ = centre v g.det * conj (centre v g.det) *
        (conj (f.val g) * h.val g) := by ring
    _ = _ := by rw [he,one_mul]

theorem reverse_intertwines (g : Mat v) (f : sections P.second P.first) :
    P.reverseEquiv hv (normalizedInduction P.second P.first g f) = centre v g.det • P.translate g (P.reverseEquiv hv f) := by
  apply Subtype.ext
  funext x
  change centre v x.det * f.val (x*g) =
    centre v g.det * (centre v (x*g).det * f.val (x*g))
  rw [map_mul,map_mul,mul_comm (centre v x.det) (centre v g.det),mul_assoc,
    ← mul_assoc,centre_mul_self,one_mul]

end Param
end
end Level23.Adelic.Uniform
