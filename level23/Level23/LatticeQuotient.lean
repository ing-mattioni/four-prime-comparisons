module
public import Level23.PeterssonAdelic

/-! The finite invariant quotient measure on Z(𝔸) GL₂(ℚ) ∖ GL₂(𝔸).
We use inversion to write the quotient with right cosets in Lean. -/
@[expose] public section
open NumberField Topology Matrix.GeneralLinearGroup MeasureTheory
open scoped MatrixGroups ComplexConjugate Pointwise ENNReal
namespace Level23.Adelic.Automorphic
noncomputable section

def full : Subgroup (G A) where
  carrier := {x | ∃ (q : G ℚ) (u : Aˣ), diagonal q * scalar2 u = x}
  one_mem' := ⟨1,1,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨q,n,rfl⟩ ⟨r,m,rfl⟩
    refine ⟨q*r,n*m,?_⟩
    rw [map_mul,map_mul]
    unfold scalar2
    rw [mul_assoc, mul_assoc (diagonal q),← mul_assoc (scalar (Fin 2) n) (diagonal r),
      scalar_commute n (diagonal r),mul_assoc]
  inv_mem' := by
    rintro _ ⟨q,n,rfl⟩
    refine ⟨q⁻¹,n⁻¹,?_⟩
    rw [map_inv,mul_inv_rev,map_inv,← map_inv scalar2,scalar2,scalar_commute]

theorem lattice_le_full : lattice ≤ full := by
  rintro _ ⟨q,n,rfl⟩
  exact ⟨q,twoInf^n,rfl⟩

abbrev X := G A ⧸ full
def proj (g : G A) : X := QuotientGroup.mk g⁻¹

theorem proj_cont : Continuous proj := QuotientGroup.continuous_mk.comp continuous_inv

theorem proj_same (x y : G A) : proj x = proj y ↔
    ∃ (q : G ℚ) (u : Aˣ), diagonal q * scalar2 u * y = x := by
  rw [proj,proj,QuotientGroup.eq,inv_inv]
  change (∃ (q : G ℚ) (u : Aˣ), diagonal q * scalar2 u = x * y⁻¹) ↔ _
  simp only [eq_mul_inv_iff_mul_eq]

theorem proj_left (γ : lattice) (g : G A) : proj (γ.val * g) = proj g := by
  obtain ⟨q,u,h⟩ := lattice_le_full γ.property
  exact (proj_same _ _).mpr ⟨q,u,by rw [h]⟩

theorem proj_right (g x : G A) : g • proj x = proj (x * g⁻¹) := by
  rw [proj,proj,mul_inv_rev,inv_inv]
  rfl

scoped instance (priority := high) xMeas : MeasurableSpace X := borel _
scoped instance xBorel : BorelSpace X := ⟨rfl⟩

def quotientVolume : Measure X := volume23.map proj

theorem quotient_apply {s : Set X} (hs : MeasurableSet s) :
    quotientVolume s = Measure.haar (proj ⁻¹' s ∩ domain) := by
  rw [quotientVolume,Measure.map_apply proj_cont.measurable hs,volume23,
    Measure.restrict_apply (hs.preimage proj_cont.measurable)]

theorem quotient_volume : 0 < quotientVolume Set.univ ∧ quotientVolume Set.univ < ⊤ := by
  rw [quotientVolume,Measure.map_apply proj_cont.measurable MeasurableSet.univ,Set.preimage_univ]
  exact ⟨volume_pos,measure_lt_top _ _⟩

instance : IsFiniteMeasure quotientVolume := ⟨quotient_volume.2⟩

theorem quotient_invariant (g : G A) (s : Set X) (hs : MeasurableSet s) :
    quotientVolume ((g • ·) ⁻¹' s) = quotientVolume s := by
  let μ : Measure (G A) := Measure.haar
  let _ := domain_section.unimodular μ domain_meas domain_finite
  have ht := (domain_section.translate g).fd μ (domain_meas.preimage (measurable_mul_const g))
  have hi (γ : lattice) : (fun x => γ • x) ⁻¹' (proj ⁻¹' s) = proj ⁻¹' s := by
    ext x
    change proj (γ.val * x) ∈ s ↔ _
    rw [proj_left]
    rfl
  rw [quotient_apply (hs.preimage (continuous_const_smul g).measurable),quotient_apply hs]
  refine Eq.trans ?_ (ht.measure_set_eq (domain_section.fd μ domain_meas)
    (hs.preimage proj_cont.measurable) hi)
  rw [← measure_preimage_mul_right μ g (proj ⁻¹' ((g • ·) ⁻¹' s) ∩ domain)]
  congr 1
  ext x
  simp only [Set.mem_preimage,Set.mem_inter_iff,proj_right,mul_inv_cancel_right]

theorem full_invariant (f h : space) {x y : G A} (he : proj x = proj y) :
    conj (f.val x) * h.val x = conj (f.val y) * h.val y := by
  obtain ⟨q,u,rfl⟩ := (proj_same _ _).mp he
  have hc (F : space) : F.val (scalar2 u * y) = central u * F.val y := by
    rw [scalar2,scalar_commute]
    exact congrFun (congrArg Subtype.val (central_character F u)) y
  rw [mul_assoc,rational,rational,hc,hc]
  rcases sq_eq_one_iff.mp (central_square u) with hu|hu <;> simp [hu]

def pairing (f h : space) : X → ℂ :=
  Quotient.lift (fun y : G A => conj (f.val y⁻¹) * h.val y⁻¹) (by
    intro x y he
    apply full_invariant
    rw [proj,proj,inv_inv,inv_inv]
    exact Quotient.sound he)

theorem pairing_proj (f h : space) (g : G A) :
    pairing f h (proj g) = conj (f.val g) * h.val g := by
  change conj (f.val g⁻¹⁻¹) * h.val g⁻¹⁻¹ = _
  rw [inv_inv]

theorem pairing_cont (f h : space) : Continuous (pairing f h) :=
  (QuotientGroup.isQuotientMap_mk full).continuous_iff.mpr
    (((continuous f).comp continuous_inv).star.mul ((continuous h).comp continuous_inv))

theorem petersson_quotient (f h : space) :
    petersson.B f h = ∫ z, pairing f h z ∂quotientVolume := by
  rw [quotientVolume,integral_map proj_cont.measurable.aemeasurable
    (pairing_cont f h).aestronglyMeasurable]
  simp_rw [pairing_proj]
  rfl

end
end Level23.Adelic.Automorphic
