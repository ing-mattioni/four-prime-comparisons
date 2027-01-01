module
public import Level23.DimensionConjugation

/-! The real Weil group, written z or z·j with j² = −1 and jz = conj(z)j.
The quotient to the two real components is continuous. -/
@[expose] public section
open scoped ComplexConjugate
namespace Level23
noncomputable section

def WReal := ℂˣ × Bool
namespace WReal

def conjugate : ℂˣ →* ℂˣ := Units.map (starRingEnd ℂ).toMonoidHom

@[simp] theorem conjugate_val (z : ℂˣ) : (conjugate z).val = conj z.val := rfl
@[simp] theorem conjugate_twice (z : ℂˣ) : conjugate (conjugate z) = z := by
  apply Units.ext
  simp

@[simp] theorem conjugate_neg (z : ℂˣ) : conjugate (-z) = -conjugate z := by
  apply Units.ext
  simp

def component (x : WReal) : Bool := x.2
def element (z : ℂˣ) (b : Bool) : WReal := (z,b)

def multiplication (x y : WReal) : WReal :=
  ((if x.2 && y.2 then -x.1 else x.1) * (if x.2 then conjugate y.1 else y.1), x.2 ^^ y.2)

def reciprocal (x : WReal) : WReal :=
  (if x.2 then -(conjugate x.1)⁻¹ else x.1⁻¹,x.2)

instance : Group WReal where
  one := (1,false)
  mul := multiplication
  inv := reciprocal
  one_mul x := by
    change (multiplication (1,false) x : ℂˣ × Bool) = x
    rcases x with ⟨z,_|_⟩ <;> simp [multiplication] <;> rfl
  mul_one x := by
    change (multiplication x (1,false) : ℂˣ × Bool) = x
    rcases x with ⟨z,_|_⟩ <;> simp [multiplication] <;> rfl
  inv_mul_cancel x := by
    change (multiplication (reciprocal x) x : ℂˣ × Bool) = (1,false)
    rcases x with ⟨z,_|_⟩ <;> simp [multiplication,reciprocal] <;> rfl
  mul_assoc x y z := by
    change (multiplication (multiplication x y) z : ℂˣ × Bool) = multiplication x (multiplication y z)
    rcases x with ⟨a,_|_⟩ <;> rcases y with ⟨b,_|_⟩ <;> rcases z with ⟨c,_|_⟩ <;>
      simp [multiplication,neg_mul,mul_neg,mul_assoc] <;> rfl

def embed : ℂˣ →* WReal where
  toFun z := (z,false)
  map_one' := rfl
  map_mul' _ _ := rfl

def j : WReal := (1,true)

theorem j_square : j*j = embed (-1) := by
  change (multiplication (1,true) (1,true) : ℂˣ × Bool) = (-1,false)
  simp [multiplication]
  rfl

theorem j_complex (z : ℂˣ) : j * embed z = embed (conjugate z) * j := by
  change (multiplication (1,true) (z,false) : ℂˣ × Bool) = multiplication (conjugate z,false) (1,true)
  simp [multiplication]
  rfl

theorem decomposition (x : WReal) : ∃ z, x = embed z ∨ x = embed z * j := by
  rcases x with ⟨z,_|_⟩
  · exact ⟨z,Or.inl rfl⟩
  · refine ⟨z,Or.inr ?_⟩
    change (z,true) = (multiplication (z,false) (1,true) : ℂˣ × Bool)
    simp [multiplication]

@[simp] theorem component_embed (z : ℂˣ) : component (embed z) = false := rfl
@[simp] theorem component_j : component j = true := rfl
@[simp] theorem component_one : component 1 = false := rfl
@[simp] theorem component_mul (x y : WReal) : component (x*y) = (component x ^^ component y) := rfl

instance : TopologicalSpace WReal := inferInstanceAs (TopologicalSpace (ℂˣ × Bool))

theorem component_continuous : Continuous component := continuous_snd

theorem conjugate_continuous : Continuous conjugate := by
  apply Units.continuous_iff.mpr
  constructor
  · exact Complex.continuous_conj.comp Units.continuous_val
  · simp only [← map_inv,conjugate_val]
    exact Complex.continuous_conj.comp (Units.continuous_val.comp continuous_inv)

local instance : ContinuousNeg ℂˣ := by
  constructor
  rw [show (Neg.neg : ℂˣ → ℂˣ) = fun z => -1 * z from funext fun _ => (neg_one_mul _).symm]
  exact continuous_const.mul continuous_id

instance : IsTopologicalGroup WReal where
  continuous_inv := by
    change Continuous (fun x : ℂˣ × Bool => (reciprocal x : ℂˣ × Bool))
    apply continuous_prod_of_discrete_right.mpr
    rintro (_|_) <;> simp only [reciprocal,Bool.false_eq_true,ite_true,ite_false]
    · exact continuous_inv.prodMk continuous_const
    · exact conjugate_continuous.inv.neg.prodMk continuous_const
  continuous_mul := by
    let r : (ℂˣ × ℂˣ) × (Bool × Bool) → ℂˣ × Bool :=
      fun x => multiplication (x.1.1,x.2.1) (x.1.2,x.2.2)
    have h : Continuous r := by
      apply continuous_prod_of_discrete_right.mpr
      rintro ⟨_|_,_|_⟩ <;>
        simp only [r,multiplication,Bool.false_eq_true,ite_true,ite_false,Bool.and_false,Bool.and_true]
      · exact (continuous_fst.mul continuous_snd).prodMk continuous_const
      · exact (continuous_fst.mul continuous_snd).prodMk continuous_const
      · exact (continuous_fst.mul (conjugate_continuous.comp continuous_snd)).prodMk continuous_const
      · exact (continuous_fst.neg.mul (conjugate_continuous.comp continuous_snd)).prodMk continuous_const
    exact h.comp (show Continuous (fun p : (ℂˣ × Bool) × (ℂˣ × Bool) =>
      ((p.1.1,p.2.1),(p.1.2,p.2.2))) by fun_prop)

end WReal
end
end Level23
