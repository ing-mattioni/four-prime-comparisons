module
public import Level23.PeterssonAdelic
public import Level23.UniHilbAction

/-! The Petersson form on the span of actual adelic translates, in Haar measure. -/
@[expose] public section
open NumberField Topology Filter MeasureTheory
open scoped MatrixGroups ComplexConjugate Pointwise ENNReal
namespace Level23.Adelic.Uniform
noncomputable section

open Automorphic (twoInf finite_two real_two dilation lattice domain domain_meas domain_finite
  domain_section volume23)
open scoped Automorphic
open Matrix.GeneralLinearGroup

variable {D : Datum}

/-- The restriction to the discrete real dilation subgroup is trivial. -/
theorem omega_two (D : Datum) : D.ω (QuotientGroup.mk twoInf) = 1 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp D.props.nonzero
  change LevelN.lift D.form x ≠ 0 at hx
  have he := LevelN.scalar_lift D.character twoInf 1 (Subgroup.one_mem _) (by
    simp [finite_two]) x
  rw [D.props.action,real_two] at he
  apply mul_right_cancel₀ hx
  exact he.trans (by norm_num)

theorem lattice_invariant (f : space D) (γ : lattice) (x : G A) : f.val (γ.val * x) = f.val x := by
  obtain ⟨q,n,h⟩ := γ.property
  have he := congrFun (congrArg Subtype.val (central_character D f (twoInf^n))) x
  have hm : (QuotientGroup.mk (twoInf ^ n) : IdeleClassGroup ℤ ℚ) = (QuotientGroup.mk twoInf)^n :=
    map_zpow (QuotientGroup.mk' (IdeleGroup.principalSubgroup ℤ ℚ)) twoInf n
  change f.val (x * dilation n) = D.ω (QuotientGroup.mk (twoInf^n)) * f.val x at he
  rw [hm,map_zpow,omega_two,one_zpow,one_mul] at he
  rw [← h,mul_assoc,rational D,dilation,scalar2,scalar_commute]
  exact he

theorem pair_int (f h : space D) :
    Integrable (fun x => conj (f.val x) * h.val x) volume23 := by
  obtain ⟨C,hC⟩ := bound D f
  obtain ⟨D₀,hD⟩ := bound D h
  refine Integrable.of_bound (((continuous D f).star.mul (continuous D h)).aestronglyMeasurable)
    (C*D₀) (Eventually.of_forall fun x => ?_)
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

theorem pair_cont (f h : space D) :
    Continuous (fun g => ∫ x, conj (f.val x) * (action D g h).val x ∂volume23) := by
  obtain ⟨C,hC⟩ := bound D f
  obtain ⟨D₀,hD⟩ := bound D h
  refine continuous_of_dominated (bound := fun _ => C*D₀)
    (fun g => (pair_int f (action D g h)).aestronglyMeasurable)
    (fun g => Eventually.of_forall fun x => ?_) (integrable_const _)
    (Eventually.of_forall fun x => ?_)
  · rw [norm_mul,Complex.norm_conj,translate]
    exact mul_le_mul (hC x) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
  · exact continuous_const.mul ((continuous D h).comp (continuous_const.mul continuous_id))

theorem pair_positive (f : space D) (hf : f ≠ 0) :
    0 < (∫ x, conj (f.val x) * f.val x ∂volume23).re := by
  let u := fun x => (conj (f.val x) * f.val x).re
  have he (x) : u x = Complex.normSq (f.val x) := by
    unfold u
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
  have hu : Continuous u := Complex.continuous_re.comp ((continuous D f).star.mul (continuous D f))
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

def petersson (D : Datum) : Form D where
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
end Level23.Adelic.Uniform
