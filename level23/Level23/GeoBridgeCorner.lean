module
public import Level23.DescentFinite
public import Level23.HZeroConditional

/-! Primitive idempotents in an arbitrary matrix commutant. Imposing the
extra equation of commuting with the given projector changes the descent
theorem into a theorem about its corner. No multiplicity-free assumption. -/
@[expose] public section
open Matrix
namespace Level23.LineB.Corner
noncomputable section

variable {k K X G : Type*} [Field k] [Field K] [Fintype X] [DecidableEq X]

/-- A nonzero projector generates a primitive summand if its algebra of
compressed correspondences has no nontrivial idempotent. -/
def Primitive {A : Type*} [Ring A] (D : G → A) (p : A) : Prop :=
  p ≠ 0 ∧ ∀ q : A, IsIdempotentElem q → (∀ g, Commute q (D g)) →
    p * q = q → q * p = q → q = 0 ∨ q = p

theorem transport {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B)
    {D : G → A} {p : A} (hp : Primitive D p) :
    Primitive (fun g => e (D g)) (e p) := by
  refine ⟨fun h => hp.1 (e.injective (h.trans (map_zero _).symm)),?_⟩
  intro q hq he hl hr
  obtain ⟨r,rfl⟩ := e.surjective q
  exact (hp.2 r (e.injective (by rw [map_mul,hq.eq]))
    (fun g => e.injective (by rw [map_mul,map_mul,(he g).eq]))
    (e.injective (by rw [map_mul,hl])) (e.injective (by rw [map_mul,hr]))).imp
    (fun h => by rw [h,map_zero]) (fun h => by rw [h])

variable (f : k →+* K) (D : G → Matrix X X k) (p : Matrix X X k)

theorem reflect :
    Primitive (fun g => f.mapMatrix (D g)) (f.mapMatrix p) → Primitive D p := by
  intro hp
  have inj : Function.Injective (f.mapMatrix : Matrix X X k →+* Matrix X X K) :=
    Matrix.map_injective f.injective
  refine ⟨fun h => hp.1 (by rw [h,map_zero]),?_⟩
  intro q hq he hl hr
  rcases hp.2 (f.mapMatrix q) (hq.map _) (fun g => (he g).map _)
    (by rw [← map_mul,hl]) (by rw [← map_mul,hr]) with h|h
  · exact .inl (inj (h.trans (map_zero _).symm))
  exact .inr (inj h)

theorem extend [IsAlgClosed k] (hp : Primitive D p) :
    Primitive (fun g => f.mapMatrix (D g)) (f.mapMatrix p) := by
  let _ := f.toAlgebra
  have inj : Function.Injective (f.mapMatrix : Matrix X X k →+* Matrix X X K) :=
    Matrix.map_injective f.injective
  refine ⟨fun he => hp.1 (inj (he.trans (map_zero _).symm)),?_⟩
  intro q hq he hl hr
  let A : Option G → Matrix X X k
    | none => p
    | some g => D g
  have hA : Descent.Equivariant K A q := by
    rintro (_|g)
    · exact (show q * f.mapMatrix p = f.mapMatrix p * q from hr.trans hl.symm)
    exact he g
  obtain ⟨r,u,hri,hre,hu,hue,hconj⟩ := Descent.projector_over_base A q hq hA
  change u * q = f.mapMatrix r * u at hconj
  have huc : Commute u (f.mapMatrix p) := hue none
  have hrc : Commute r p := hre none
  have hrl : p * r = r := by
    apply inj
    apply hu.mul_right_cancel
    rw [map_mul,mul_assoc,← hconj,← mul_assoc,← huc.eq,mul_assoc,hl]
  rcases hp.2 r hri (fun g => hre (some g)) hrl (hrc.eq.trans hrl) with h|h
  · left
    apply hu.mul_left_cancel
    rw [hconj,h,map_zero,zero_mul,mul_zero]
  right
  apply hu.mul_left_cancel
  rw [hconj,h,huc.eq]

theorem invariant [IsAlgClosed k] :
    Primitive (fun g => f.mapMatrix (D g)) (f.mapMatrix p) ↔ Primitive D p :=
  ⟨reflect f D p, extend f D p⟩

end
end Level23.LineB.Corner
