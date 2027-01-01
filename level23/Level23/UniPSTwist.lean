module
public import Level23.UniPSMap
public import Level23.UniPSEigen

/-! The Fricke translate in the quadratically twisted induction. Its level and central character are unchanged even when the central character is nontrivial at the uniformizer. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section
open Principal (Mat diag_ne tri_mul tri_inv tri_diag evalChar evalChar_mul evalChar_coe
  avgK avg_conj avg_add avg_smul avg_pos avg_nonneg avg_invariant integral_cell up down big_chart
  ball_cyclic finite_cells)

local instance factUniPSTwist (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable {v : Place} [Spec v]

open Principal (multiplier compactInner sections normalizedInduction opposite iw iw_iff
  det_norm scalar_iw iw_swap affine_conj affine affine_diagN opposite_corner opposite_inv)

theorem opposite_iw (hv : bad v) (k : Mat v) (hk : k ∈ levelP v) :
    opposite k ∈ iw v := by
  have hi := level_le_ints _ hk
  have hw : k ∈ iw v := (iw_iff _ _).mpr ⟨hi,(((levelP_iff _ _).mp hk).1.2 hv).1⟩
  have hd := det_norm k⁻¹ ((Principal.ints _).inv_mem hi)
  rw [map_inv] at hd
  rw [opposite,affine_conj]
  exact (iw _).mul_mem (scalar_iw _ hd) ((iw_swap _ _).mpr hw)

theorem opposite_cond (hv : bad v) (k : Mat v) (hk : k ∈ levelP v) :
    condP v (opposite k) := by
  obtain ⟨hi,hw⟩ := (iw_iff _ _).mp (opposite_iw hv k hk)
  refine ⟨hi.1,fun _ => ⟨hw,?_⟩⟩
  rw [opposite_corner]
  exact (((levelP_iff _ _).mp hk).2.2 hv).2

theorem opposite_level (hv : bad v) (k : Mat v) (hk : k ∈ levelP v) :
    opposite k ∈ levelP v := by
  rw [levelP_iff,opposite_inv]
  exact ⟨opposite_cond hv _ hk,opposite_cond hv _ ((levelP _).inv_mem hk)⟩

theorem detChar_square (g : Mat v) :
    centre v g.det * centre v g.det = 1 := centre_mul_self v _

namespace Param
variable (P : Param v)

def twistedIso (g : Mat v) : P.H ≃ₗᵢ[ℂ] P.H where
  toFun x := centre v g.det • P.π g x
  invFun x := centre v g.det • P.π g⁻¹ x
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
    change ‖centre v g.det • P.π g x‖ = _
    rw [norm_smul,centre,Spec.ω_norm,one_mul,LinearIsometryEquiv.norm_map]

def twist : Mat v →* (P.H ≃ₗᵢ[ℂ] P.H) where
  toFun := P.twistedIso
  map_one' := by
    ext x
    change centre v (1 : Mat v).det • P.π 1 x = x
    rw [map_one,map_one,map_one,one_smul]
    rfl
  map_mul' g h := by
    ext x
    change centre v (g*h).det • P.π (g*h) x =
      centre v g.det • P.π g (centre v h.det • P.π h x)
    rw [map_mul,map_mul,P.act_mul,map_smul,smul_smul]

theorem twist_apply (g : Mat v) (x : P.H) :
    P.twist g x = centre v g.det • P.π g x := rfl

theorem twist_mul (g h : Mat v) (x : P.H) :
    P.twist (g*h) x = P.twist g (P.twist h x) := by
  rw [map_mul]
  rfl

def fricke : P.H := P.π (affine v) P.unit
def reversedCoeff (g : Mat v) : ℂ := inner ℂ P.fricke (P.twist g P.fricke)

theorem fricke_coeff (g : Mat v) :
    P.reversedCoeff g = centre v g.det * P.coeff ((affine v)⁻¹ * g * (affine v)) := by
  rw [reversedCoeff,twist_apply,inner_smul_right,fricke,coeff,mul_assoc (affine v)⁻¹,
    ← (P.π (affine v)).inner_map_map P.unit (P.π ((affine v)⁻¹ * _) P.unit),
    ← P.act_mul (affine v),mul_inv_cancel_left,P.act_mul]

theorem twist_total (V : Submodule ℂ P.H) (hc : IsClosed (V : Set P.H))
    (hw : ∀ g, P.twist g P.fricke ∈ V) : V = ⊤ := by
  apply P.total V hc
  intro g
  have he := V.smul_mem (centre v (g * (affine v)⁻¹).det) (hw (g*(affine v)⁻¹))
  rw [P.twist_apply,fricke,smul_smul,detChar_square,one_smul,← P.act_mul,
    inv_mul_cancel_right] at he
  exact he

theorem twist_center (r : (localRing v)ˣ) (x : P.H) :
    P.twist (scalar2 r) x = centre v r • x := by
  have hd (t : (localRing v)ˣ) : (scalar2 t).det = t*t := by
    apply Units.ext
    rw [scalar2_scaleP,Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two]
    simp [scale]
  rw [twist_apply,hd,map_mul,centre_mul_self,one_smul,act_center]

theorem rev_inverse (g : Mat v) : P.reversedCoeff g⁻¹ = conj (P.reversedCoeff g) := by
  rw [reversedCoeff,reversedCoeff,inner_conj_symm,
    ← (P.twist g).inner_map_map P.fricke (P.twist g⁻¹ P.fricke),
    ← P.twist_mul,mul_inv_cancel,map_one]
  rfl

theorem rev_level (hv : bad v) (k : Mat v) (hk : k ∈ levelP v) :
    P.twist k P.fricke = P.fricke := by
  have he : k * affine v = affine v * (scalar2 k.det * opposite k) := by
    rw [opposite,← mul_assoc (scalar2 k.det),← map_mul,mul_inv_cancel,map_one,one_mul]; group
  rw [fricke,twist_apply,← P.act_mul,he,P.act_mul,P.act_mul,P.act_level _ (opposite_level hv k hk),
    P.act_center,map_smul,smul_smul,centre_mul_self,one_smul]

theorem rev_left (hv : bad v) (g k : Mat v) (h : k ∈ levelP v) :
    P.reversedCoeff (k*g) = P.reversedCoeff g := by
  have he := (P.twist k).inner_map_map P.fricke (P.twist g P.fricke)
  rw [P.rev_level hv k h] at he
  rw [reversedCoeff,twist_mul,he,reversedCoeff]

theorem rev_right (hv : bad v) (g k : Mat v) (h : k ∈ levelP v) :
    P.reversedCoeff (g*k) = P.reversedCoeff g := by
  rw [reversedCoeff,twist_mul,rev_level _ hv _ h,reversedCoeff]

theorem rev_center (r : (localRing v)ˣ) (g : Mat v) :
    P.reversedCoeff (scalar2 r * g) = centre v r * P.reversedCoeff g := by
  rw [reversedCoeff,twist_mul,twist_center,inner_smul_right,reversedCoeff]

end Param
end
end Level23.Adelic.Uniform
