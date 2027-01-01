module
public import Level23.HardyRealization

/-! The closed cyclic subrepresentation at infinity and the induced
unitary action on the canonical Szegő space. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold InnerProductSpace ComplexConjugate
namespace Level23.Adelic.Automorphic.Form
open Arch
noncomputable section

variable (B : Form)
theorem sample_in_orbit (x : Domain) :
    ∃ (g : G ℝ) (c : ℂ), B.sample x = c • B.archRep g B.pure := by
  rcases x with ⟨b,z⟩
  let a := ((J • z).toSL2R : G ℝ)
  cases b
  · exact ⟨a,(Real.sqrt (J • z).im : ℂ)⁻¹,B.sample0 z⟩
  · refine ⟨J*a,(Real.sqrt (J • z).im : ℂ)⁻¹,?_⟩
    rw [sample1,wave,map_smul,rep_mul]

theorem orbit_in_sample (g : G ℝ) :
    ∃ (x : Domain) (c : ℂ), B.archRep g B.pure = c • B.sample x := by
  have he (z : ℍ) : B.sample (false,J • z) = B.wave z := by
    rw [sample0,← mul_smul,← sq,J_sq,one_smul]
  rcases g.det.ne_zero.lt_or_gt with hg|hg
  · have hp : 0 < (J*g).det.val := by
      rw [map_mul,det_J,Units.val_mul,Units.val_neg,Units.val_one,neg_one_mul]
      exact neg_pos.mpr hg
    refine ⟨(true,J • ((J*g) • I)),weight (J*g),?_⟩
    have H := congrArg (B.archRep J) (B.wave_raw (J*g) hp)
    rw [← rep_mul,← mul_assoc,← sq,J_sq,one_mul,map_smul,← he,sample_J] at H
    exact H
  · exact ⟨(false,J • (g • I)),weight g,by rw [he,wave_raw _ _ hg]⟩

theorem realCyclic_eq :
    B.realCyclic = (Submodule.span ℂ
      (Set.range fun g => B.archRep g B.vector)).topologicalClosure := by
  apply congrArg Submodule.topologicalClosure
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨g,c,h⟩ := B.sample_in_orbit x
    rw [h,pure,map_smul,smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self g))
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨x,c,h⟩ := B.orbit_in_sample g
    have H : B.vector = (‖B.vector‖ : ℂ) • B.pure := by
      rw [pure,smul_smul,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr B.vector_ne_zero),one_smul]
    change B.archRep g B.vector ∈ _
    rw [H,map_smul,h,smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))

theorem real_stable (g : G ℝ) (u : B.H) (hu : u ∈ B.realCyclic) :
    B.archRep g u ∈ B.realCyclic := by
  let L := (B.archRep g).toContinuousLinearEquiv.toContinuousLinearMap
  have H : B.realCyclic ≤ B.realCyclic.comap L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (B.realCyclic_closed.preimage L.continuous)
    rintro _ ⟨x,rfl⟩
    obtain ⟨a,c,h⟩ := B.sample_in_orbit x
    obtain ⟨y,d,hd⟩ := B.orbit_in_sample (g*a)
    change B.archRep g (B.sample x) ∈ B.realCyclic
    rw [h,map_smul,← rep_mul,hd,smul_smul]
    exact Submodule.smul_mem _ _ (B.sample_mem y)
  exact H hu

def realIso (g : G ℝ) : B.realCyclic ≃ₗᵢ[ℂ] B.realCyclic where
  toFun x := ⟨B.archRep g x.val,B.real_stable g x.val x.property⟩
  invFun x := ⟨B.archRep g⁻¹ x.val,B.real_stable g⁻¹ x.val x.property⟩
  left_inv x := Subtype.ext (show B.archRep g⁻¹ (B.archRep g x.val) = x.val by
    rw [← rep_mul,inv_mul_cancel,rep_one])
  right_inv x := Subtype.ext (show B.archRep g (B.archRep g⁻¹ x.val) = x.val by
    rw [← rep_mul,mul_inv_cancel,rep_one])
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (map_smul (B.archRep g) c x.val)
  norm_map' x := (B.archRep g).norm_map _

def localReal : G ℝ →* (B.realCyclic ≃ₗᵢ[ℂ] B.realCyclic) where
  toFun := B.realIso
  map_one' := by apply LinearIsometryEquiv.ext; intro x; exact Subtype.ext (B.rep_one x.val)
  map_mul' g h := by apply LinearIsometryEquiv.ext; intro x; exact Subtype.ext (B.rep_mul g h x.val)

variable [Fact szegoMatrix.PosSemidef]

def onHardy (hh : B.ArchHolomorphic) :
    G ℝ →* (RKHS.OfKernel szegoMatrix ≃ₗᵢ[ℂ] RKHS.OfKernel szegoMatrix) where
  toFun g := ((B.equivalence hh).symm.trans (B.localReal g)).trans (B.equivalence hh)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    simp
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    simp [map_mul]

theorem intertwining (hh : B.ArchHolomorphic) (g : G ℝ) (v : B.realCyclic) :
    B.equivalence hh (B.localReal g v) = B.onHardy hh g (B.equivalence hh v) := by
  change _ = B.equivalence hh (B.localReal g ((B.equivalence hh).symm (B.equivalence hh v)))
  rw [LinearIsometryEquiv.symm_apply_apply]

end
end Level23.Adelic.Automorphic.Form
