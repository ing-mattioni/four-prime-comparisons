module
public import Level23.Siegel
public import Level23.AutomorphicOrbit

/-! Lifting finite real volume to a finite adelic cover inside a determinant shell. -/
@[expose] public section
open MeasureTheory
open scoped MatrixGroups Pointwise ENNReal
namespace Level23.Adelic.Siegel
noncomputable section

def integerBox : Set (G F) :=
  {g | (∀ i j, g i j ∈ integers) ∧ (∀ i j, g⁻¹ i j ∈ integers)}

theorem integerBox_compact : IsCompact integerBox := by
  let S : Set (Matrix (Fin 2) (Fin 2) F) := (integers : Set F).matrix
  have hs : IsCompact S := integers_compact.matrix
  have hv : IsCompact (MulOpposite.op '' S) := hs.image MulOpposite.opHomeomorph.continuous
  have he : integerBox = Units.embedProduct _ ⁻¹' (S ×ˢ (MulOpposite.op '' S)) := by
    ext g
    refine ⟨fun h => ⟨h.1,_,h.2,rfl⟩,fun h => ?_⟩
    obtain ⟨y,hy,he⟩ := h.2
    have e : y = (g⁻¹).val := MulOpposite.op_injective he
    exact ⟨h.1,e ▸ hy⟩
  rw [he]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage (hs.prod hv)

theorem integerBox_mul {g h : G F} (hg : g ∈ integerBox) (hh : h ∈ integerBox) :
    g*h ∈ integerBox := by
  have hmul {x y : G F} (hx : ∀ i j, x i j ∈ integers) (hy : ∀ i j, y i j ∈ integers) :
      ∀ i j, (x*y) i j ∈ integers := by
    intro i j
    rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]
    exact integers.add_mem (integers.mul_mem (hx _ _) (hy _ _)) (integers.mul_mem (hx _ _) (hy _ _))
  exact ⟨hmul hg.1 hh.1,by rw [mul_inv_rev]; exact hmul hh.2 hg.2⟩

theorem finite_mod (γ : SL(2,ℤ)) : qFinite (modRat γ) ∈ integerBox := by
  have h (δ : SL(2,ℤ)) (i j : Fin 2) : qFinite (modRat δ) i j ∈ integers := by
    change qf ((δ i j : ℤ) : ℚ) ∈ integers
    rw [map_intCast]
    exact intCast_mem _ _
  exact ⟨h γ,by rw [← map_inv,← map_inv]; exact h _⟩

def normalize (g : G ℝ) : SL(2,ℝ) :=
  ⟨(g * scale g.det⁻¹ 1).val,by
    rw [← Matrix.GeneralLinearGroup.val_det_apply,map_mul,det_scale,mul_one,mul_inv_cancel]
    rfl⟩

theorem normalize_cont : Continuous normalize := by
  have hs : Continuous (fun u : ℝˣ => scale u⁻¹ 1) := by
    apply Units.continuous_iff.mpr
    constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [scale] <;> fun_prop (disch := exact fun x : ℝˣ => x.ne_zero)
  exact (Units.continuous_val.comp
    (continuous_id.mul (hs.comp Matrix.GeneralLinearGroup.continuous_det))).subtype_mk _

theorem normalize_mul (g : SL(2,ℝ)) (h : G ℝ) : normalize ((g : G ℝ) * h) = g * normalize h := by
  apply Subtype.ext
  change (((g : G ℝ) * h) * scale _ 1).val = (g.val * (h * scale h.det⁻¹ 1).val)
  rw [map_mul,Matrix.SpecialLinearGroup.coeToGL_det,one_mul,mul_assoc]
  rfl

def coord : G A → SL(2,ℝ) := fun x => normalize (arch x)
theorem coord_cont : Continuous coord := normalize_cont.comp arch_cont

def detBox : Set ℝˣ := {u | u.val ∈ Set.Icc (1:ℝ) 4}

theorem detBox_compact : IsCompact detBox := by
  let T := Set.Icc (1:ℝ) 4
  have ht : IsCompact T := isCompact_Icc
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) T :=
    continuousOn_id.inv₀ (fun _ hx => (lt_of_lt_of_le zero_lt_one hx.1).ne')
  have hv := (ht.image_of_continuousOn hi).image MulOpposite.opHomeomorph.continuous
  have he : detBox =
      Units.embedProduct _ ⁻¹' (T ×ˢ (MulOpposite.op '' ((fun x : ℝ => x⁻¹) '' T))) := by
    ext u
    refine ⟨fun h => ⟨h,_,⟨u.val,h,rfl⟩,?_⟩,fun h => h.1⟩
    change MulOpposite.op (u.val⁻¹) = MulOpposite.op (u⁻¹).val
    rw [Units.val_inv_eq_inv_val]
  rw [he]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage (ht.prod hv)

def sector : Set (G A) :=
  {x | finitePart x ∈ integerBox ∧ (arch x).det ∈ detBox}

theorem sector_closed : IsClosed sector :=
  (integerBox_compact.isClosed.preimage finite_cont).inter
    (detBox_compact.isClosed.preimage (Matrix.GeneralLinearGroup.continuous_det.comp arch_cont))

def realLift (p : SL(2,ℝ) × ℝˣ) : G ℝ := (p.1 : G ℝ) * (scale p.2⁻¹ 1)⁻¹

theorem realLift_cont : Continuous realLift := by
  have hs : Continuous (fun u : ℝˣ => scale u⁻¹ 1) := by
    apply Units.continuous_iff.mpr
    constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [scale] <;> fun_prop (disch := exact fun x : ℝˣ => x.ne_zero)
  exact (Matrix.SpecialLinearGroup.continuous_toGL.comp continuous_fst).mul
    (hs.comp continuous_snd).inv

theorem realLift_inv (x : G ℝ) : realLift (normalize x,x.det) = x := by
  have he : (normalize x : G ℝ) = x * scale x.det⁻¹ 1 := Units.ext rfl
  exact (congrArg (fun y => y * (scale x.det⁻¹ 1)⁻¹) he).trans (mul_inv_cancel_right _ _)

theorem compact_piece (hj : Continuous (Function.uncurry join))
    (hj' : ∀ x : G A, join (arch x) (finitePart x) = x) {K : Set SL(2,ℝ)} (hk : IsCompact K) :
    IsCompact (coord ⁻¹' K ∩ sector) := by
  have hr := (hk.prod detBox_compact).image realLift_cont
  have ht := (hr.prod integerBox_compact).image hj
  refine ht.of_isClosed_subset ((hk.isClosed.preimage coord_cont).inter sector_closed) ?_
  rintro x ⟨h₁,h₂,h₃⟩
  exact ⟨(arch x,finitePart x),⟨⟨(coord x,(arch x).det),⟨h₁,h₃⟩,realLift_inv _⟩,h₂⟩,hj' _⟩

end
end Level23.Adelic.Siegel
