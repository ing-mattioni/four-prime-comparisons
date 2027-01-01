module
public import Level23.Dimension23
public import Level23.DimensionLevel

/-! A multiplicity-one criterion for actual adelic functions.
The bound is used at every cusp by transporting the real height. -/
@[expose] public section
open NumberField Topology Filter Matrix.GeneralLinearGroup UpperHalfPlane CongruenceSubgroup
open OMA.P_mo_398280_R1_H4
open scoped MatrixGroups ModularForm Manifold
namespace Level23.Adelic
noncomputable section

def point (z : ℍ) := join (z.toSL2R : G ℝ) 1

def lowerForm (f : G A → ℂ) (z : ℍ) := f (point z) / (Real.sqrt z.im : ℂ)

/-- Automorphy, prescribed central character, finite level and weight. -/
structure TypeOne (f : G A → ℂ) : Prop where
  rational (q x) : f (diagonal q * x) = f x
  finite (x k) : arch k = 1 → finitePart k ∈ K1 → f (x * k) = f x
  centre (u x) : f (x * scalar2 u) = central u * f x
  weight (x : G A) (k : G ℝ) : 0 < k.det.val → k • I = I →
    f (x * join k 1) = ((Real.sqrt k.det.val : ℂ) / denom k I) * f x

theorem typeOne_lift : TypeOne lift := ⟨left,right,central_action,rotation⟩

theorem lower_lift : lowerForm lift = fFun := by
  funext z
  rw [lowerForm,point,restriction,mul_div_cancel_left₀]
  exact_mod_cast (Real.sqrt_pos.mpr z.im_pos).ne'

namespace TypeOne
variable {f : G A → ℂ} (h : TypeOne f)
include h

theorem agree {x y : G A} (ha : arch x = arch y) (hx : finitePart x ∈ K1)
    (hy : finitePart y ∈ K1) : f x = f y := by
  have H := h.finite x (x⁻¹*y) (by simp [ha]) (by
    rw [map_mul,map_inv]
    exact K1.mul_mem (K1.inv_mem hx) hy)
  rwa [mul_inv_cancel_left,eq_comm] at H

theorem reduce {x : G A} (hf : finitePart x ∈ K1) (hp : 0 < (arch x).det.val) :
    f x / lift x = f (point (arch x • I)) / lift (point (arch x • I)) := by
  let z := arch x • I
  let s := (z.toSL2R : G ℝ)
  let k := s⁻¹ * arch x
  have hs : s.det = 1 := Matrix.SpecialLinearGroup.coeToGL_det _
  have hz : s • I = z := z.toSL2R_smul_I
  have hk : k • I = I := by
    unfold k
    rw [mul_smul]
    exact inv_smul_eq_iff.mpr hz.symm
  have hd : 0 < k.det.val := by simpa only [k,map_mul,map_inv,hs,inv_one,one_mul] using hp
  have ha : arch x = arch (point z * join k 1) := by
    simp [point,k,s]
  have hb : finitePart (point z * join k 1) ∈ K1 := by simp [point]
  rw [h.agree ha hf hb,typeOne_lift.agree ha hf hb,
    h.weight _ _ hd hk,rotation _ _ hd hk]
  apply mul_div_mul_left _ _
  exact div_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hd).ne') (denom_ne_zero _ _)

theorem left_reduce (x : G A) (q : G ℚ) (hq : Good x q) :
    f x / lift x =
      f (point ((qReal q * arch x) • I)) / lift (point ((qReal q * arch x) • I)) := by
  have ha : arch (diagonal q * x) = qReal q * arch x := by rw [map_mul,arch_diag]
  have hb : finitePart (diagonal q * x) ∈ K1 := by rw [map_mul,finite_diag]; exact hq.1
  have he := h.reduce hb (by rw [ha]; exact hq.2)
  rwa [ha,h.rational,left] at he

theorem ratio_gamma (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 23) (z : ℍ) :
    f (point (γ • z)) / lift (point (γ • z)) = f (point z) / lift (point z) := by
  obtain ⟨u,hr,hk⟩ := finite_correction γ hγ
  let x := point z * scalar2 u
  have ha : qReal (modRat γ) * arch x = modReal γ * (z.toSL2R : G ℝ) := by
    rw [qReal_modRat,show x = point z * scalar2 u from rfl,map_mul arch,point,arch_join,
      show arch (scalar2 u) = scalar2 (realUnit u) from
        Matrix.GeneralLinearGroup.map_scalar _ _,hr,map_one,mul_one]
  have hq : Good x (modRat γ) := by
    constructor
    · rw [show x = point z * scalar2 u from rfl,map_mul finitePart,point,finite_join,one_mul,
        show finitePart (scalar2 u) = scalar2 (finiteUnit u) from
          Matrix.GeneralLinearGroup.map_scalar _ _]
      exact hk
    · rw [ha,map_mul,mod_det,one_mul,Matrix.SpecialLinearGroup.coeToGL_det]
      exact one_pos
  have hz : (z.toSL2R : G ℝ) • I = z := z.toSL2R_smul_I
  have he := h.left_reduce x (modRat γ) hq
  rw [ha,mul_smul,hz] at he
  refine he.symm.trans ?_
  unfold x
  rw [h.centre,central_action]
  apply mul_div_mul_left _ _
  exact fun H => zero_ne_one (α := ℂ) (by simpa [H] using central_square u)

theorem gamma (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 23) (z : ℍ) :
    lowerForm f (γ • z) =
      Classical.character (γ 1 1) * (γ 1 0 * (z : ℂ) + γ 1 1) * lowerForm f z := by
  have he (w : ℍ) : lowerForm f w = f (point w) / lift (point w) * fFun w := by
    have H := everywhere_nonzero (point w)
    rw [point,restriction] at H
    have h₁ := left_ne_zero_of_mul H
    have h₂ := right_ne_zero_of_mul H
    rw [lowerForm,point,restriction]
    field_simp
  rw [he,he,h.ratio_gamma γ hγ,Classical.transform γ hγ]
  ring

end TypeOne
end
end Level23.Adelic
