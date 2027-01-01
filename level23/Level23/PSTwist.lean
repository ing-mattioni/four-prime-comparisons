module
public import Level23.PSEigen
public import Level23.PSMeasureI
public import Level23.PSTotal

/-! Determinant twist and the translated reference vector for the reversed ordering at 23. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Principal
noncomputable section

local instance factPSTwist (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place}

abbrev M23 := Mat place23
abbrev W23 := affine place23

theorem detChar_square (g : M23) :
    centre place23 g.det * centre place23 g.det = 1 := by
  rw [← sq]
  exact omega_square (IdeleClassGroup.ofAdicCompletion ℤ ℚ place23 (fromPadic place23 g.det))

namespace Param
variable (P : Param place23)

def twistedIso (g : M23) : P.H ≃ₗᵢ[ℂ] P.H where
  toFun x := centre place23 g.det • P.π g x
  invFun x := centre place23 g.det • P.π g⁻¹ x
  left_inv x := by
    dsimp only
    rw [map_smul,smul_smul,detChar_square,one_smul,← P.act_mul,inv_mul_cancel,map_one]
    rfl
  right_inv x := by
    dsimp only
    rw [map_smul,smul_smul,detChar_square,one_smul,← P.act_mul,mul_inv_cancel,map_one]
    rfl
  map_add' x y := by rw [map_add,smul_add]
  map_smul' c x := by rw [map_smul,smul_comm]; rfl
  norm_map' x := by
    change ‖centre place23 g.det • P.π g x‖ = _
    rw [norm_smul,centre_norm,one_mul,LinearIsometryEquiv.norm_map]

def twist : M23 →* (P.H ≃ₗᵢ[ℂ] P.H) where
  toFun := P.twistedIso
  map_one' := by
    ext x
    change centre place23 (1 : M23).det • P.π 1 x = x
    rw [map_one,map_one,map_one,one_smul]
    rfl
  map_mul' g h := by
    ext x
    change centre place23 (g*h).det • P.π (g*h) x =
      centre place23 g.det • P.π g (centre place23 h.det • P.π h x)
    rw [map_mul,map_mul,P.act_mul,map_smul,smul_smul]

theorem twist_apply (g : M23) (x : P.H) :
    P.twist g x = centre place23 g.det • P.π g x := rfl

theorem twist_mul (g h : M23) (x : P.H) :
    P.twist (g*h) x = P.twist g (P.twist h x) := by
  rw [map_mul]
  rfl

def fricke : P.H := P.π W23 P.unit
def reversedCoeff (g : M23) : ℂ := inner ℂ P.fricke (P.twist g P.fricke)

theorem fricke_coeff (g : M23) :
    P.reversedCoeff g = centre place23 g.det * P.coeff (W23⁻¹ * g * W23) := by
  rw [reversedCoeff,twist_apply,inner_smul_right,fricke,coeff,mul_assoc W23⁻¹,
    ← (P.π W23).inner_map_map P.unit (P.π (W23⁻¹ * _) P.unit),
    ← P.act_mul W23,mul_inv_cancel_left,P.act_mul]

theorem twist_total (V : Submodule ℂ P.H) (hc : IsClosed (V : Set P.H))
    (hw : ∀ g, P.twist g P.fricke ∈ V) : V = ⊤ := by
  apply P.total V hc
  intro g
  have he := V.smul_mem (centre place23 (g * W23⁻¹).det) (hw (g*W23⁻¹))
  rw [P.twist_apply,fricke,smul_smul,detChar_square,one_smul,← P.act_mul,
    inv_mul_cancel_right] at he
  exact he

theorem twist_center (r : (place23.adicCompletion ℚ)ˣ) (x : P.H) :
    P.twist (scalar2 (toPadic place23 r)) x = omegaP place23 r • x := by
  have hd (t : (localRing place23)ˣ) : (scalar2 t).det = t*t := by
    apply Units.ext
    rw [scalar2_scaleP,Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two]
    simp [scale]
  rw [twist_apply,hd,map_mul,← sq,show centre place23 (toPadic place23 r) ^ 2 = 1 from
    omega_square (IdeleClassGroup.ofAdicCompletion ℤ ℚ place23 (fromPadic place23 (toPadic place23 r))),one_smul,act_center]

theorem rev_inverse (g : M23) : P.reversedCoeff g⁻¹ = conj (P.reversedCoeff g) := by
  rw [reversedCoeff,reversedCoeff,inner_conj_symm,
    ← (P.twist g).inner_map_map P.fricke (P.twist g⁻¹ P.fricke),
    ← P.twist_mul,mul_inv_cancel,map_one]
  rfl

end Param

end
end Level23.Adelic.Principal
