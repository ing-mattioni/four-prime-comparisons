module
public import Level23.AdelicTopology
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

open NumberField Topology Filter Matrix.GeneralLinearGroup MeasureTheory
namespace Level23.Adelic
noncomputable section

abbrev principal := AdeleRing.principalSubgroup ℤ ℚ
abbrev CircleA := A ⧸ principal
abbrev πA := QuotientAddGroup.mk' principal

abbrev inj (q : ℚ) : A := algebraMap ℚ A q

def embedReal (t : ℝ) : A := (realInverse t,0)

theorem realInverse_cont : Continuous realInverse := by
  apply continuous_pi
  intro v
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal v)
  have he : Isometry e :=
    InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal (IsTotallyReal.isReal v)
  change Continuous e.symm
  exact he.isEmbedding.isInducing.continuous_iff.mpr (by simpa [Function.comp_def] using!
    (continuous_id : Continuous (@id ℝ)))

theorem embedReal_cont : Continuous embedReal :=
  realInverse_cont.prodMk continuous_const

theorem arch_inj (q : ℚ) : archRing (inj q) = (q : ℝ) := by
  change (archRing.comp (algebraMap ℚ A)) q = _
  rw [Subsingleton.elim (archRing.comp (algebraMap ℚ A)) (Rat.castHom ℝ)]
  rfl

theorem real_arch (x : A) : realInverse (archRing x) = x.1 := by
  funext v
  obtain rfl : v = infinity := Subsingleton.elim _ _
  exact (InfinitePlace.Completion.ringEquivRealOfIsReal
    (IsTotallyReal.isReal infinity)).symm_apply_apply _

def box : Set A :=
  (realInverse '' Set.Icc (0:ℝ) 1) ×ˢ (integers : Set F)

theorem box_compact : IsCompact box :=
  (isCompact_Icc.image realInverse_cont).prod integers_compact

theorem cover (x : A) : ∃ y ∈ box, πA y = πA x := by
  obtain ⟨q,hq⟩ := approx x.2
  let z := archRing x - q
  let n := ⌊z⌋
  let a := q + n
  refine ⟨x - inj a, ⟨?_,?_⟩, ?_⟩
  · refine ⟨Int.fract z, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    rw [← real_arch (x - inj a), map_sub, arch_inj]
    simp only [Int.fract,z,a,n,Rat.cast_add,Rat.cast_intCast,sub_sub]
  · change x.2 - qf (q + (n : ℚ)) ∈ integers
    rw [map_add,map_intCast,← sub_sub]
    exact integers.sub_mem hq (intCast_mem _ _)
  · rw [map_sub,show πA (inj a) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩,sub_zero]

theorem box_surj : πA '' box = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact QuotientAddGroup.induction_on x cover

scoped instance circle_compact : CompactSpace CircleA :=
  isCompact_univ_iff.mp (box_surj ▸ box_compact.image
    (show Continuous πA from QuotientAddGroup.continuous_mk))

scoped instance adele_t2 : T2Space A := inferInstanceAs (T2Space (((v : InfinitePlace ℚ) → v.Completion) × F))

theorem discrete_principal : DiscreteTopology principal := by
  have H : Continuous archRing :=
    InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
      (IsTotallyReal.isReal infinity) |>.continuous.comp
      ((_root_.continuous_apply infinity).comp continuous_fst)
  rw [discreteTopology_iff_isOpen_singleton_zero]
  let S := (archRing ⁻¹' Set.Ioo (-1 : ℝ) 1) ∩ finiteRing ⁻¹' (integers : Set F)
  have ho : IsOpen S :=
    (isOpen_Ioo.preimage H).inter (integer_open.preimage continuous_snd)
  suffices he : {0} = (Subtype.val : principal → A) ⁻¹' S by
    rw [he]; exact ho.preimage continuous_subtype_val
  ext x
  rw [Set.mem_singleton_iff,Set.mem_preimage]
  constructor
  · rintro rfl
    change archRing 0 ∈ Set.Ioo (-1:ℝ) 1 ∧ finiteRing 0 ∈ integers
    simp
  · rintro ⟨ha,hf⟩
    obtain ⟨q,hq⟩ := x.property
    change inj q = x.val at hq
    change archRing x.val ∈ Set.Ioo (-1:ℝ) 1 at ha
    change finiteRing x.val ∈ integers at hf
    rw [← hq,arch_inj] at ha
    rw [← hq] at hf
    obtain ⟨n,rfl⟩ := (integral_rat q).mp hf
    have Hn : -1 < n ∧ n < 1 := by exact_mod_cast (show -1 < ((n:ℚ):ℝ) ∧ ((n:ℚ):ℝ) < 1 from ha)
    have h : n = 0 := by omega
    apply Subtype.ext
    rw [← hq,h]
    simp [inj]

scoped instance closed_principal : IsClosed (principal : Set A) := by
  have := discrete_principal
  exact AddSubgroup.isClosed_of_discreteTopology

theorem upper_diag (q : ℚ) : upperRightHom (inj q) = diagonal (upperRightHom q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal,glMap,upperRightHom_apply,inj]

theorem unip_left (x : G A) (a : A) (q : ℚ) :
    lift (upperRightHom (inj q + a) * x) = lift (upperRightHom a * x) := by
  rw [AddChar.map_add_eq_mul,upper_diag,mul_assoc,left]

def along (x : G A) : CircleA → ℂ :=
  Quotient.lift (fun a : A => lift (upperRightHom a * x)) (by
    intro a b hab
    obtain ⟨q,hq⟩ := QuotientAddGroup.eq.mp (Quotient.sound hab)
    change inj q = -a + b at hq
    simpa [hq,add_comm,add_assoc] using (unip_left x a q).symm)

theorem along_cont (x : G A) : Continuous (along x) :=
  (QuotientAddGroup.isQuotientMap_mk principal).continuous_iff.mpr
    (lift_continuous.comp (continuous_upperRightHom.mul continuous_const))

scoped instance circle_measurable : MeasurableSpace CircleA := borel _
scoped instance circle_borel : BorelSpace CircleA := ⟨rfl⟩

noncomputable def μ : Measure CircleA := Measure.addHaar

end
end Level23.Adelic
