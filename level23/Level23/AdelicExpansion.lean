module
public import Level23.AdelicCuspidal
public import Level23.Whittaker

/-! The integer-frequency characters of the adelic circle, and the Fourier
expansion of the level 23 lift on translates of the classical section. -/

@[expose] public section
open NumberField Topology Filter Matrix.GeneralLinearGroup UpperHalfPlane
open OMA.P_mo_398280_R1_H4
open scoped Real
namespace Level23.Adelic
noncomputable section

theorem integral_representative (a : CircleA) : ∃ x : A, x.2 ∈ integers ∧ πA x = a := by
  obtain ⟨x,hx,he⟩ := (show a ∈ πA '' box by rw [box_surj]; trivial)
  exact ⟨x,hx.2,he⟩

/-- On representatives with integral finite part only the real phase remains. -/
def additive (n : ℤ) (a : CircleA) : ℂ :=
  Complex.exp (2 * π * Complex.I * n * archRing (integral_representative a).choose)

theorem additive_integral (n : ℤ) {x : A} (hx : x.2 ∈ integers) :
    additive n (πA x) = Complex.exp (2 * π * Complex.I * n * archRing x) := by
  let y := (integral_representative (πA x)).choose
  have hy : y.2 ∈ integers ∧ πA y = πA x := (integral_representative (πA x)).choose_spec
  obtain ⟨q,hq⟩ := QuotientAddGroup.eq.mp hy.2.symm
  change inj q = -x + y at hq
  have h : qf q ∈ integers := by
    change (inj q).2 ∈ integers
    rw [hq]
    exact integers.add_mem (integers.neg_mem hx) hy.1
  obtain ⟨k,rfl⟩ := (integral_rat q).mp h
  have he : archRing y = archRing x + (k : ℝ) := by
    rw [← Rat.cast_intCast, ← arch_inj, hq, map_add, map_neg]
    ring
  change Complex.exp (2 * π * Complex.I * n * archRing y) = _
  rw [he,Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n*k,by push_cast; ring⟩

theorem additive_mul (n : ℤ) (a b : CircleA) :
    additive n (a + b) = additive n a * additive n b := by
  obtain ⟨x,hx,rfl⟩ := integral_representative a
  obtain ⟨y,hy,rfl⟩ := integral_representative b
  rw [← map_add,additive_integral n (x := x+y) (integers.add_mem hx hy),
    additive_integral n hx, additive_integral n hy, map_add, Complex.ofReal_add,
    mul_add,Complex.exp_add]

theorem additive_real (n : ℤ) (t : ℝ) :
    additive n (πA (embedReal t)) = Complex.exp (2 * π * Complex.I * n * t) := by
  have he : archRing (embedReal t) = t :=
    (InfinitePlace.Completion.ringEquivRealOfIsReal
      (IsTotallyReal.isReal infinity)).apply_symm_apply _
  rw [additive_integral n (x := embedReal t) integers.zero_mem,he]

theorem norm_additive (n : ℤ) (a : CircleA) : ‖additive n a‖ = 1 := by
  simp [additive, Complex.norm_exp, Complex.mul_re]

theorem additive_continuous (n : ℤ) : Continuous (additive n) := by
  apply (QuotientAddGroup.isQuotientMap_mk principal).continuous_iff.mpr
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨q,hq⟩ := approx x.2
  have ha : Continuous archRing :=
    InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
      (IsTotallyReal.isReal infinity) |>.continuous.comp
      ((_root_.continuous_apply infinity).comp continuous_fst)
  have hc : Continuous (fun y : A =>
      Complex.exp (2 * π * Complex.I * n * archRing (y - inj q))) := by fun_prop
  have ho : IsOpen {y : A | y.2 - qf q ∈ integers} :=
    integer_open.preimage (continuous_snd.sub continuous_const)
  apply hc.continuousAt.congr
  refine Filter.eventuallyEq_of_mem (ho.mem_nhds hq) (fun y hy => ?_)
  change Complex.exp _ = additive n (πA y)
  rw [← additive_integral n (x := y - inj q) hy, map_sub,
    show πA (inj q) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ⟨q,rfl⟩,sub_zero]

theorem upper_integral {x : F} (hx : x ∈ integers) : upper x ∈ K1 := by
  have H (t : F) (ht : t ∈ integers) : cond (upper t) := by
    refine ⟨?_,deep_zero,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [upper,ht]
    · simpa [upper] using deep_zero
  exact ⟨H x hx,H (-x) (integers.neg_mem hx)⟩

theorem upper_arch (x : A) : arch (upperRightHom x) = upper (archRing x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [arch,glMap,upperRightHom_apply,upper]

theorem upper_finite (x : A) : finitePart (upperRightHom x) = upper x.2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finitePart,glMap,upperRightHom_apply,upper,finiteRing]
  rfl

theorem upper_translate (t : ℝ) (z : ℍ) :
    upper t * (z.toSL2R : G ℝ) = ((t +ᵥ z).toSL2R : G ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,Matrix.mul_apply,Fin.sum_univ_two,add_div]
  ring

theorem along_integral (z : ℍ) {x : A} (hx : x.2 ∈ integers) :
    along (join (z.toSL2R : G ℝ) 1) (πA x) =
      Real.sqrt z.im * fFun (archRing x +ᵥ z) := by
  change lift (upperRightHom x * join (z.toSL2R : G ℝ) 1) = _
  rw [lift_base, map_mul, arch_join, upper_arch, upper_translate, realValue_from_z, vadd_im]
  · rw [map_mul, finite_join, upper_finite, mul_one]
    exact upper_integral hx
  · rw [map_mul, arch_join, upper_arch, upper_translate, Matrix.SpecialLinearGroup.coeToGL_det]
    simp

/-- Global Fourier series on the adelic circle for every point of the classical section. -/
theorem expansion (z : ℍ) (a : CircleA) :
    HasSum (fun n : ℤ ↦ Whittaker.c n * Whittaker.W (|(n : ℝ)| * z.im) *
      Complex.exp (2 * π * Complex.I * n * z.re) * additive n a)
      (along (join (z.toSL2R : G ℝ) 1) a) := by
  obtain ⟨x,hx,rfl⟩ := integral_representative a
  rw [along_integral z hx]
  have H := Whittaker.hasSum (archRing x +ᵥ z)
  rw [vadd_im,zpow_one] at H
  refine H.congr_fun (fun n => ?_)
  rw [vadd_re,additive_integral n hx,Complex.ofReal_add,mul_add,
    Complex.exp_add]
  ring

end
end Level23.Adelic
