module
public import Level23.GeoInterface

/-! Explicit inversion of the six-dimensional regular representation.
The inverse matrix is defined over ℚ and works over every field of
characteristic zero. The two columns of the plane are kept separate. -/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section

abbrev Plane (k : Type) := Fin 2 → k
abbrev Blocks (k : Type) := (k × k) × (Plane k × Plane k)

variable (k : Type) [Field k]

def sg (s : S) : k := ((Equiv.Perm.sign s : ℤˣ) : ℤ)

theorem sg_mul (s t : S) : sg k (s*t) = sg k s * sg k t := by
  simp [sg]

def st : Representation k S (Plane k) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Int.castRingHom k).mapMatrix.toMonoidHom.comp std)

def diagonal (s : S) (x : Blocks k) : Blocks k :=
  ((x.1.1,sg k s * x.1.2),(st k s x.2.1,st k s x.2.2))

def synthesis : Blocks k →ₗ[k] (S → k) where
  toFun x t := x.1.1 + sg k t⁻¹ * x.1.2 +
    (st k t⁻¹ x.2.1) 0 + (st k t⁻¹ x.2.2) 1
  map_add' x y := by ext t; simp; ring
  map_smul' a x := by ext t; simp; ring

theorem translation (s : S) (x : Blocks k) (t : S) :
    synthesis k (diagonal k s x) t = synthesis k x (s⁻¹ * t) := by
  simp [synthesis,diagonal,sg_mul,mul_assoc]

def delta (s : S) : Blocks k :=
  ((1,sg k s),(st k s (Pi.single 0 2),st k s (Pi.single 1 2)))

theorem delta_diagonal (s t : S) : diagonal k s (delta k t) = delta k (s*t) := by
  simp [diagonal,delta,sg_mul]

set_option maxHeartbeats 1500000 in
theorem integral_delta (s : S) :
    1 + ((Equiv.Perm.sign s : ℤˣ) : ℤ) + (std s 0 0) * 2 + (std s 1 1) * 2 =
      (if s = 1 then 6 else 0 : ℤ) := by
  revert s
  decide +kernel

theorem at_one (s : S) : synthesis k (delta k s) 1 = if s = 1 then 6 else 0 := by
  have he := congrArg (Int.castRingHom k) (integral_delta s)
  have hc (i : Fin 2) : st k s (Pi.single i 2) i = (std s i i : k) * 2 := by
    change ((std s).map (Int.castRingHom k)).mulVec (Pi.single i 2) i = _
    simp [Matrix.mulVec_single]
  simpa [synthesis,delta,hc,sg,apply_ite] using he

theorem delta_eval (s t : S) : synthesis k (delta k s) t = if s = t then 6 else 0 := by
  have h := translation k t⁻¹ (delta k s) 1
  rw [delta_diagonal,at_one,inv_inv,mul_one] at h
  simpa only [inv_mul_eq_one,eq_comm (a := t)] using h.symm

variable [CharZero k]

theorem synthesis_surjective : Function.Surjective (synthesis k) := by
  intro f
  refine ⟨∑ s : S, (f s / 6) • delta k s,?_⟩
  ext t
  rw [map_sum,Finset.sum_apply]
  simp [delta_eval,apply_ite]

omit [CharZero k] in
theorem block_rank : Module.finrank k (Blocks k) = 6 := by
  simp [Blocks,Plane,Module.finrank_prod]

theorem six : Fintype.card S = 6 := by
  rw [Fintype.card_perm,Fintype.card_fin]; rfl

def fourier : Blocks k ≃ₗ[k] (S → k) :=
  LinearEquiv.ofBijective (synthesis k)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [block_rank,Module.finrank_pi,six])).mpr (synthesis_surjective k),synthesis_surjective k⟩

end
end Level23.Artin.CubicFamily.Split
