module
public import Level23.UniHilbPetersson
public import Level23.HZeroCusp

/-!
Realization in L² on a measurable section. The cuspidal subspace is the
closed span of restrictions of continuous square-integrable cusp functions
with the prescribed central character. Values of the dense vectors refer to actual
representatives and hence remain meaningful on individual unipotent orbits.
-/
@[expose] public section
open NumberField MeasureTheory Matrix.GeneralLinearGroup
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Level23.Adelic.Uniform
noncomputable section

open Automorphic (Ambient volume23 twoInf dilation lattice domain_section sectionRight sectionTranslate
  sectionTranslate_one sectionTranslate_mul sectionTranslate_ae sectionRight_preserving)
open scoped Automorphic

variable (D : Datum)

def IsCusp (f : G A → ℂ) : Prop :=
  Continuous f ∧ (∀ q x, f (diagonal q * x) = f x) ∧
  (∀ (u : Aˣ) x, f (x * scalar2 u) = D.ω (QuotientGroup.mk u) * f x) ∧
  (∀ x, (∫ z, period x f z ∂μ) = (0:ℂ))

def cuspL2 : Submodule ℂ Ambient :=
  (Submodule.span ℂ {F : Ambient | ∃ f : G A → ℂ, (IsCusp D) f ∧ ∃ h : MemLp f 2 volume23,
    h.toLp f = F}).topologicalClosure

theorem space_cusp (f : (space D)) : (IsCusp D) f.val := by
  refine ⟨continuous D f,rational D f,?_,cusp D f⟩
  intro u x
  exact congrFun (congrArg Subtype.val (central_character D f u)) x

theorem memL2 (f : (space D)) : MemLp f.val 2 volume23 := by
  obtain ⟨C,h⟩ := bound D f
  exact MemLp.of_bound (continuous D f).aestronglyMeasurable C (Filter.Eventually.of_forall h)

def includeL2 : (space D) →ₗ[ℂ] Ambient where
  toFun f := (memL2 D f).toLp f.val
  map_add' f h := MemLp.toLp_add (memL2 D f) (memL2 D h)
  map_smul' c f := MemLp.toLp_const_smul c (memL2 D f)

theorem includeL2_ae (f : (space D)) : ((includeL2 D) f : G A → ℂ) =ᵐ[volume23] f.val :=
  (memL2 D f).coeFn_toLp

theorem include_inner (f h : (space D)) :
    inner ℂ ((includeL2 D) f) ((includeL2 D) h) = (petersson D).B f h := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [includeL2_ae D f,includeL2_ae D h] with x hx hy
  rw [hx,hy,RCLike.inner_apply,mul_comm]

theorem include_norm (f : (space D)) : ‖(includeL2 D) f‖ = ‖(petersson D).embed f‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) ((petersson D).embed f),
    include_inner,Form.inner_embed]

def realize : (petersson D).H →ₗᵢ[ℂ] Ambient :=
  (includeL2 D).extendOfIsometry (petersson D).dense (include_norm D)

theorem realize_embed (f : (space D)) : (realize D) ((petersson D).embed f) = (includeL2 D) f :=
  (includeL2 D).extendOfIsometry_eq (petersson D).dense (include_norm D) f

theorem realize_cuspidal (v : (petersson D).H) : (realize D) v ∈ (cuspL2 D) := by
  have hc : IsClosed ((cuspL2 D) : Set Ambient) := Submodule.isClosed_topologicalClosure _
  refine (petersson D).dense.induction_on v (hc.preimage (realize D).continuous) ?_
  intro f
  rw [realize_embed]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span
    (show (includeL2 D) f ∈ {F : Ambient | ∃ u : G A → ℂ, (IsCusp D) u ∧ ∃ h : MemLp u 2 volume23,
        h.toLp u = F} from ⟨_,space_cusp D f,memL2 D f,rfl⟩))

theorem realize_translate (f : (space D)) (g : G A) :
    ((realize D) ((petersson D).π g ((petersson D).embed f)) : G A → ℂ) =ᵐ[volume23] fun x => f.val (x * g) := by
  rw [Form.π_embed,realize_embed]
  exact includeL2_ae D _

section
variable {D}
theorem IsCusp.lattice_fixed {f : G A → ℂ} (hf : (IsCusp D) f) (γ : lattice) (x : G A) :
    f (γ.val * x) = f x := by
  obtain ⟨q,n,h⟩ := γ.property
  have hm : (QuotientGroup.mk (twoInf ^ n) : IdeleClassGroup ℤ ℚ) = (QuotientGroup.mk twoInf)^n :=
    map_zpow (QuotientGroup.mk' (IdeleGroup.principalSubgroup ℤ ℚ)) twoInf n
  have he := hf.2.2.1 (twoInf^n) x
  change f (x * dilation n) = D.ω (QuotientGroup.mk (twoInf^n)) * f x at he
  rw [hm,map_zpow,omega_two,one_zpow,one_mul] at he
  rw [← h,mul_assoc,hf.2.1,dilation,scalar2,scalar_commute]
  exact he

theorem IsCusp.translate {f : G A → ℂ} (hf : (IsCusp D) f) (g : G A) :
    (IsCusp D) (fun x => f (x*g)) := by
  refine ⟨hf.1.comp (continuous_id.mul continuous_const),?_,?_,?_⟩
  · intro q x
    dsimp only
    rw [mul_assoc,hf.2.1]
  · intro u x
    dsimp only
    rw [mul_assoc,scalar2,scalar_commute,← mul_assoc]
    exact hf.2.2.1 u (x*g)
  · intro x
    have he : period x (fun y => f (y*g)) = period (x*g) f := by
      funext z
      exact congrArg f (mul_assoc _ x g)
    rw [he,hf.2.2.2]

theorem IsCusp.translated_eq {f : G A → ℂ} (hf : (IsCusp D) f) (g : G A) :
    f ∘ sectionRight g = fun x => f (x*g) := by
  funext x
  exact hf.lattice_fixed (domain_section (x*g)).exists.choose (x*g)

theorem IsCusp.translate_mem {f : G A → ℂ} (hf : (IsCusp D) f)
    (h : MemLp f 2 volume23) (g : G A) : MemLp (fun x => f (x*g)) 2 volume23 := by
  rw [← hf.translated_eq g]
  exact h.comp_measurePreserving (sectionRight_preserving g)

theorem IsCusp.translate_toLp {f : G A → ℂ} (hf : (IsCusp D) f) (h : MemLp f 2 volume23) (g : G A) :
    sectionTranslate g (h.toLp f) = (hf.translate_mem h g).toLp _ := by
  apply Lp.ext
  refine (sectionTranslate_ae g _).trans ?_
  refine ((sectionRight_preserving g).quasiMeasurePreserving.ae_eq_comp h.coeFn_toLp).trans ?_
  rw [hf.translated_eq]
  exact (hf.translate_mem h g).coeFn_toLp.symm

end

theorem cusp_translate (g : G A) : (cuspL2 D) ≤ (cuspL2 D).comap (sectionTranslate g).toLinearMap := by
  have hc : IsClosed ((cuspL2 D) : Set Ambient) := Submodule.isClosed_topologicalClosure _
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (hc.preimage (sectionTranslate g).continuous)
  rintro _ ⟨f,hf,h,rfl⟩
  change sectionTranslate g (h.toLp f) ∈ (cuspL2 D)
  rw [hf.translate_toLp h g]
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  exact ⟨_,hf.translate g,hf.translate_mem h g,rfl⟩

def cuspTranslate (g : G A) : (cuspL2 D) →ₗᵢ[ℂ] (cuspL2 D) where
  toLinearMap := ((sectionTranslate g).toLinearMap.comp (cuspL2 D).subtype).codRestrict (cuspL2 D)
    (fun v => cusp_translate D g v.property)
  norm_map' v := (sectionTranslate g).norm_map v.val

theorem cuspTranslate_onto (g : G A) : Function.Surjective ((cuspTranslate D) g) := by
  intro v
  refine ⟨(cuspTranslate D) g⁻¹ v,Subtype.ext ?_⟩
  change sectionTranslate g (sectionTranslate g⁻¹ v.val) = v.val
  rw [← sectionTranslate_mul,mul_inv_cancel,sectionTranslate_one]

def cuspAction : G A →* ((cuspL2 D) ≃ₗᵢ[ℂ] (cuspL2 D)) where
  toFun g := LinearIsometryEquiv.ofSurjective ((cuspTranslate D) g) (cuspTranslate_onto D g)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    exact Subtype.ext (sectionTranslate_one x.val)
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    exact Subtype.ext (sectionTranslate_mul g h x.val)

theorem cuspAction_val (g : G A) (v : (cuspL2 D)) :
    ((cuspAction D) g v).val = sectionTranslate g v.val := rfl

theorem cuspAction_ae (g : G A) (v : (cuspL2 D)) :
    (((cuspAction D) g v).val : G A → ℂ) =ᵐ[volume23] v.val ∘ sectionRight g :=
  sectionTranslate_ae g v.val

theorem cusp_central (u : Aˣ) (v : (cuspL2 D)) :
    (cuspAction D) (scalar2 u) v = D.ω (QuotientGroup.mk u) • v := by
  let L : Ambient →ₗ[ℂ] Ambient :=
    (sectionTranslate (scalar2 u)).toLinearMap - D.ω (QuotientGroup.mk u) • LinearMap.id
  have hc : IsClosed (LinearMap.ker L : Set Ambient) :=
    isClosed_eq ((sectionTranslate (scalar2 u)).continuous.sub
      (continuous_const.smul continuous_id)) continuous_const
  have he : (cuspL2 D) ≤ LinearMap.ker L := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
    rintro _ ⟨f,hf,h,rfl⟩
    change sectionTranslate (scalar2 u) (h.toLp f) - D.ω (QuotientGroup.mk u) • h.toLp f = 0
    rw [sub_eq_zero,hf.translate_toLp h]
    apply Lp.ext
    refine (hf.translate_mem h _).coeFn_toLp.trans ?_
    filter_upwards [Lp.coeFn_smul (D.ω (QuotientGroup.mk u)) (h.toLp f),h.coeFn_toLp] with x hx hy
    rw [hx,Pi.smul_apply,hy]
    exact hf.2.2.1 u x
  exact Subtype.ext (sub_eq_zero.mp (LinearMap.mem_ker.mp (he v.property)))

end
end Level23.Adelic.Uniform
