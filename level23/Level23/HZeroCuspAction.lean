module
public import Level23.HZeroCuspSection

/-! Unitary translations on L² of the lattice section and on its closed
cuspidal subspace of central character omega. -/
@[expose] public section
open NumberField MeasureTheory Matrix.GeneralLinearGroup
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Level23.Adelic.Automorphic
noncomputable section

def sectionTranslate (g : G A) : Ambient →ₗᵢ[ℂ] Ambient :=
  Lp.compMeasurePreservingₗᵢ ℂ (sectionRight g) (sectionRight_preserving g)

theorem sectionTranslate_ae (g : G A) (v : Ambient) :
    (sectionTranslate g v : G A → ℂ) =ᵐ[volume23] v ∘ sectionRight g :=
  Lp.coeFn_compMeasurePreserving v (sectionRight_preserving g)

theorem sectionTranslate_one (v : Ambient) : sectionTranslate 1 v = v := by
  apply Lp.ext
  refine (sectionTranslate_ae 1 v).trans ?_
  filter_upwards [ae_restrict_mem domain_meas] with x hx
  rw [Function.comp_apply,sectionRight,mul_one,returnPoint_self hx]

theorem sectionTranslate_mul (g h : G A) (v : Ambient) :
    sectionTranslate (g*h) v = sectionTranslate g (sectionTranslate h v) := by
  apply Lp.ext
  refine (sectionTranslate_ae _ _).trans ?_
  refine Filter.EventuallyEq.trans ?_ (sectionTranslate_ae _ _).symm
  have he := (sectionRight_preserving g).quasiMeasurePreserving.ae_eq_comp
    (sectionTranslate_ae h v)
  filter_upwards [he] with x hx
  exact (congrArg (fun y => v y) (sectionRight_mul g h x)).trans hx.symm

theorem IsCusp.lattice_fixed {f : G A → ℂ} (hf : IsCusp f) (γ : lattice) (x : G A) :
    f (γ.val * x) = f x := by
  obtain ⟨q,n,h⟩ := γ.property
  have hc : central twoInf = 1 := by rw [arch_sign _ finite_two,real_two]; norm_num
  have he := hf.2.2.1 (twoInf^n) x
  change f (x * dilation n) = central (twoInf^n) * f x at he
  rw [map_zpow,hc,one_zpow,one_mul] at he
  rw [← h,mul_assoc,hf.2.1,dilation,scalar2,scalar_commute]
  exact he

theorem IsCusp.translate {f : G A → ℂ} (hf : IsCusp f) (g : G A) :
    IsCusp (fun x => f (x*g)) := by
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

theorem IsCusp.translated_eq {f : G A → ℂ} (hf : IsCusp f) (g : G A) :
    f ∘ sectionRight g = fun x => f (x*g) := by
  funext x
  exact hf.lattice_fixed (domain_section (x*g)).exists.choose (x*g)

theorem IsCusp.translate_mem {f : G A → ℂ} (hf : IsCusp f)
    (h : MemLp f 2 volume23) (g : G A) : MemLp (fun x => f (x*g)) 2 volume23 := by
  rw [← hf.translated_eq g]
  exact h.comp_measurePreserving (sectionRight_preserving g)

theorem IsCusp.translate_toLp {f : G A → ℂ} (hf : IsCusp f) (h : MemLp f 2 volume23) (g : G A) :
    sectionTranslate g (h.toLp f) = (hf.translate_mem h g).toLp _ := by
  apply Lp.ext
  refine (sectionTranslate_ae g _).trans ?_
  refine ((sectionRight_preserving g).quasiMeasurePreserving.ae_eq_comp h.coeFn_toLp).trans ?_
  rw [hf.translated_eq]
  exact (hf.translate_mem h g).coeFn_toLp.symm

theorem cusp_translate (g : G A) : cuspL2 ≤ cuspL2.comap (sectionTranslate g).toLinearMap := by
  have hc : IsClosed (cuspL2 : Set Ambient) := Submodule.isClosed_topologicalClosure _
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (hc.preimage (sectionTranslate g).continuous)
  rintro _ ⟨f,hf,h,rfl⟩
  change sectionTranslate g (h.toLp f) ∈ cuspL2
  rw [hf.translate_toLp h g]
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  exact ⟨_,hf.translate g,hf.translate_mem h g,rfl⟩

def cuspTranslate (g : G A) : cuspL2 →ₗᵢ[ℂ] cuspL2 where
  toLinearMap := ((sectionTranslate g).toLinearMap.comp cuspL2.subtype).codRestrict cuspL2
    (fun v => cusp_translate g v.property)
  norm_map' v := (sectionTranslate g).norm_map v.val

theorem cuspTranslate_onto (g : G A) : Function.Surjective (cuspTranslate g) := by
  intro v
  refine ⟨cuspTranslate g⁻¹ v,Subtype.ext ?_⟩
  change sectionTranslate g (sectionTranslate g⁻¹ v.val) = v.val
  rw [← sectionTranslate_mul,mul_inv_cancel,sectionTranslate_one]

def cuspAction : G A →* (cuspL2 ≃ₗᵢ[ℂ] cuspL2) where
  toFun g := LinearIsometryEquiv.ofSurjective (cuspTranslate g) (cuspTranslate_onto g)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    exact Subtype.ext (sectionTranslate_one x.val)
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    exact Subtype.ext (sectionTranslate_mul g h x.val)

theorem cuspAction_val (g : G A) (v : cuspL2) :
    (cuspAction g v).val = sectionTranslate g v.val := rfl

theorem cuspAction_ae (g : G A) (v : cuspL2) :
    ((cuspAction g v).val : G A → ℂ) =ᵐ[volume23] v.val ∘ sectionRight g :=
  sectionTranslate_ae g v.val

theorem cusp_central (u : Aˣ) (v : cuspL2) :
    cuspAction (scalar2 u) v = central u • v := by
  let L : Ambient →ₗ[ℂ] Ambient :=
    (sectionTranslate (scalar2 u)).toLinearMap - central u • LinearMap.id
  have hc : IsClosed (LinearMap.ker L : Set Ambient) :=
    isClosed_eq ((sectionTranslate (scalar2 u)).continuous.sub
      (continuous_const.smul continuous_id)) continuous_const
  have he : cuspL2 ≤ LinearMap.ker L := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
    rintro _ ⟨f,hf,h,rfl⟩
    change sectionTranslate (scalar2 u) (h.toLp f) - central u • h.toLp f = 0
    rw [sub_eq_zero,hf.translate_toLp h]
    apply Lp.ext
    refine (hf.translate_mem h _).coeFn_toLp.trans ?_
    filter_upwards [Lp.coeFn_smul (central u) (h.toLp f),h.coeFn_toLp] with x hx hy
    rw [hx,Pi.smul_apply,hy]
    exact hf.2.2.1 u x
  exact Subtype.ext (sub_eq_zero.mp (LinearMap.mem_ker.mp (he v.property)))

end
end Level23.Adelic.Automorphic
