module
public import Level23.LatticeDomain
public import Level23.UnitaryForm

/-! The Petersson form on the span of actual adelic translates, in Haar measure. -/
@[expose] public section
open NumberField Topology Filter MeasureTheory
open scoped MatrixGroups ComplexConjugate Pointwise ENNReal
namespace Level23.Adelic.Automorphic
noncomputable section

def domain : Set (G A) := fundamental.choose
theorem domain_meas : MeasurableSet domain := fundamental.choose_spec.1
theorem domain_finite : Measure.haar domain ≠ ⊤ := fundamental.choose_spec.2.1
theorem domain_section : Lattice.Section lattice domain := fundamental.choose_spec.2.2
def volume23 : Measure (G A) := Measure.haar.restrict domain

instance : IsFiniteMeasure volume23 := ⟨by
    rw [volume23,Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr domain_finite⟩

theorem volume_pos : 0 < volume23 Set.univ := by
  rw [volume23,Measure.restrict_apply_univ]
  exact pos_iff_ne_zero.mpr ((domain_section.fd _ domain_meas).measure_ne_zero (NeZero.ne _))

theorem pair_int (f h : space) :
    Integrable (fun x => conj (f.val x) * h.val x) volume23 := by
  obtain ⟨C,hC⟩ := bound f
  obtain ⟨D,hD⟩ := bound h
  refine Integrable.of_bound (((continuous f).star.mul (continuous h)).aestronglyMeasurable)
    (C*D) (Eventually.of_forall fun x => ?_)
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

theorem pair_cont (f h : space) :
    Continuous (fun g => ∫ x, conj (f.val x) * (action g h).val x ∂volume23) := by
  obtain ⟨C,hC⟩ := bound f
  obtain ⟨D,hD⟩ := bound h
  refine continuous_of_dominated (bound := fun _ => C*D)
    (fun g => (pair_int f (action g h)).aestronglyMeasurable)
    (fun g => Eventually.of_forall fun x => ?_) (integrable_const _)
    (Eventually.of_forall fun x => ?_)
  · rw [norm_mul,Complex.norm_conj,translate]
    exact mul_le_mul (hC x) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
  · exact continuous_const.mul ((continuous h).comp (continuous_const.mul continuous_id))

theorem pair_positive (f : space) (hf : f ≠ 0) :
    0 < (∫ x, conj (f.val x) * f.val x ∂volume23).re := by
  let u := fun x => (conj (f.val x) * f.val x).re
  have he (x) : u x = Complex.normSq (f.val x) := by
    unfold u
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
  have hu : Continuous u := Complex.continuous_re.comp ((continuous f).star.mul (continuous f))
  have hn : 0 ≤ u := fun x => by rw [he]; exact Complex.normSq_nonneg _
  have hs : IsOpen (Function.support u) := isOpen_ne_fun hu continuous_const
  have hp : (Function.support u).Nonempty := by
    by_contra! h
    apply hf
    apply Subtype.ext
    funext x
    have hz : u x = 0 := not_ne_iff.mp (by simpa only [← Function.mem_support,h] using
      (Set.notMem_empty x))
    rw [he,Complex.normSq_eq_zero] at hz
    exact hz
  have hi : ∀ γ : lattice, γ • Function.support u = Function.support u := by
    intro γ
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem,Function.mem_support,Function.mem_support,he,he]
    change Complex.normSq (f.val ((γ⁻¹).val * x)) ≠ 0 ↔ _
    rw [lattice_invariant]
  have hreal : (∫ x, u x ∂volume23) = (∫ x, conj (f.val x) * f.val x ∂volume23).re :=
    integral_re (pair_int f f)
  rw [← hreal, integral_pos_iff_support_of_nonneg hn (pair_int f f).re,volume23,
    Measure.restrict_apply hs.measurableSet]
  exact pos_iff_ne_zero.mpr fun h =>
    (hs.measure_pos Measure.haar hp).ne' ((domain_section.fd Measure.haar domain_meas).measure_zero_of_invariant _ hi h)

def petersson : Form where
  B f h := ∫ x, conj (f.val x) * h.val x ∂volume23
  symm f h := by
    rw [← integral_conj]
    simp only [map_mul,starRingEnd_self_apply,mul_comm]
  add f h v := by
    rw [← integral_add (pair_int f v) (pair_int h v)]
    apply integral_congr_ae
    filter_upwards with x
    change conj (f.val x + h.val x) * v.val x = _
    rw [map_add,add_mul]
  smul f h a := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    change conj (a * f.val x) * h.val x = _
    rw [map_mul,mul_assoc]
  positive := pair_positive
  invariant f h g := domain_section.translate_integral Measure.haar domain_meas domain_finite
    (fun x => conj (f.val x) * h.val x) (by intro γ x; simp only [lattice_invariant]) g
  coeff := pair_cont

end
end Level23.Adelic.Automorphic
