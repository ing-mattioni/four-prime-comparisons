module
public import Level23.SplAnalytic
public import Level23.FamThetaLawSlash
public import Level23.FamLocalRatio

/-! Evaluate the Gauss sum with its actual complex phase.
The binary form x² + Nxy + N(N+1)y²/4 has discriminant −N,
yet reduces to x² modulo N. Two evaluations of its character average
turn the principal theta multiplier into the primitive Gauss sum. -/
@[expose] public section
open Complex DirichletCharacter
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section

theorem square_average {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hquad : χ.IsQuadratic) (z : ℂ)
    (hs : ∀ a : ZMod N, IsUnit a → (∑ x : ZMod N, ZMod.stdAddChar (x^2*a)) = χ a * z) :
    gaussSum χ ZMod.stdAddChar = z := by
  have hn : (∑ a : ZMod N, χ a * χ a) ≠ 0 := by
    have hu : χ * χ = 1 := by rw [← sq,hquad.sq_eq_one]
    change (∑ a : ZMod N, (χ * χ) a) ≠ 0
    rw [hu,MulChar.sum_one_eq_card_units]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  calc
    _ = ∑ x : ZMod N, gaussSum χ (ZMod.stdAddChar.mulShift (x^2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [gaussSum_mulShift_of_isPrimitive _ hχ,hquad.inv,map_pow,sq]
    _ = ∑ a : ZMod N, χ a * (∑ x : ZMod N, ZMod.stdAddChar (x^2*a)) := by
      simp only [gaussSum,AddChar.mulShift_apply,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : IsUnit a
      · rw [hs a ha,mul_assoc]
      rw [MulChar.map_nonunit _ ha,zero_mul,zero_mul,zero_mul]

theorem square_phase {N : ℕ} [NeZero N] (b : ℤ)
    (hb : 4*b = (N : ℤ)+1) (hs : Squarefree N) (ho : _root_.Odd N)
    (a : ZMod N) (ha : IsUnit a) :
    (∑ x : ZMod N, ZMod.stdAddChar (x^2*a)) =
      (jacobiSym (a.val : ℤ) N : ℂ) * (I * ↑(Real.sqrt N)) := by
  have hd : 4*1*((N : ℤ)*b)-(N : ℤ)^2 = (N : ℤ) := by
    linear_combination (N : ℤ) * hb
  let f : Form (N : ℝ) :=
    ⟨1,N,(N : ℤ)*b,by decide,by exact_mod_cast hd⟩
  have hg : gaussBinary 1 N ((N : ℤ)*b) 1 N = (N:ℂ)*I*↑(Real.sqrt N) :=
    f.gauss_one ho.pos N (dvd_refl _)
  have hc : IsCoprime (a.val : ℤ) (N : ℤ) :=
    ((ZMod.coe_int_isUnit_iff_isCoprime _ _).mp (by simpa using ha)).symm
  have hr := gaussBinary_ratio 1 N ((N : ℤ)*b) a.val N N 1 hd hs
    (mul_one _).symm (Nat.coprime_one_right _) ho hc
  rw [hg] at hr
  have he : gaussBinary 1 N ((N : ℤ)*b) a.val N =
      (N : ℂ) * (∑ x : ZMod N, ZMod.stdAddChar (x^2*a)) := by
    simp [gaussBinary,Finset.mul_sum,mul_comm a]
  rw [he] at hr
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℂ) |>.mpr hs.ne_zero)
  rw [hr]
  ring

theorem sign_gauss (m : Parameter) [NeZero (disc m).natAbs] :
    gaussSum (nebentypus (disc m)) ZMod.stdAddChar = I * ↑(Real.sqrt (level m)) := by
  obtain ⟨a,he,hs⟩ := normalized_discr m
  have h := level_mod_eight m he
  have hn := negative_factor m he
  refine square_average _ (nebentypus_primitive m he hs) (nebentypus_quadratic hn) _ ?_
  intro x hx
  let b := ((disc m).natAbs + 1) / 4
  have hb : 4*(b : ℤ) = ((disc m).natAbs : ℤ)+1 := by unfold b; omega
  have hg := square_phase b hb (Int.squarefree_natAbs.mpr hs) (Nat.odd_iff.mpr (by omega)) x hx
  rw [← nebentypus_int hn,Int.cast_natCast,ZMod.natCast_zmod_val] at hg
  exact hg

end
end Level23.Artin.CubicFamily.Split
