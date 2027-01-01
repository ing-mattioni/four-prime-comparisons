module
public import Level23.HardyFormulas
public import Level23.UnitaryPlaces
public import Level23.LatticeTopology

/-! The canonical real factor of the global Petersson representation. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold InnerProductSpace ComplexConjugate
namespace Level23.Adelic.Automorphic
open Form
noncomputable section

theorem Form.realCyclic_eq_local (B : Form) :
    B.realCyclic = B.localSpace realInc.range := by
  rw [realCyclic_eq,localSpace]
  apply congrArg Submodule.topologicalClosure
  apply congrArg (Submodule.span ℂ)
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨realInc g,⟨g,rfl⟩⟩,rfl⟩
  · rintro ⟨⟨s,g,rfl⟩,rfl⟩
    exact ⟨g,rfl⟩

instance szego_psd : Fact szegoMatrix.PosSemidef := ⟨petersson.szego_positive weak_holomorphic⟩

def infinityAction : G ℝ →* (Hardy ≃ₗᵢ[ℂ] Hardy) := petersson.onHardy weak_holomorphic

def toSzego : petersson.realCyclic ≃ₗᵢ[ℂ] Hardy := petersson.equivalence weak_holomorphic

theorem toSzego_intertwines (g : G ℝ) (v : petersson.realCyclic) :
    toSzego (petersson.localReal g v) = infinityAction g (toSzego v) :=
  petersson.intertwining weak_holomorphic g v

def hardyEmbedding : Hardy →ₗᵢ[ℂ] petersson.H :=
  petersson.realCyclic.subtypeₗᵢ.comp toSzego.symm.toLinearIsometry

theorem hardyEmbedding_apply (v : Hardy) :
    hardyEmbedding v = (toSzego.symm v).val := rfl

theorem hardyEmbedding_mem (v : Hardy) :
    hardyEmbedding v ∈ petersson.realCyclic := (toSzego.symm v).property

theorem hardyEmbedding_intertwines (g : G ℝ) (v : Hardy) :
    hardyEmbedding (infinityAction g v) = petersson.archRep g (hardyEmbedding v) := by
  have H := toSzego_intertwines g (toSzego.symm v)
  rw [LinearIsometryEquiv.apply_symm_apply] at H
  rw [← H,hardyEmbedding_apply,LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem hardyEmbedding_sample (x : Domain) :
    hardyEmbedding (Sz x) = petersson.sample x := by
  have H : toSzego ⟨petersson.sample x,petersson.sample_mem x⟩ = Sz x :=
    petersson.equivalence_sample weak_holomorphic x
  rw [← H,hardyEmbedding_apply,LinearIsometryEquiv.symm_apply_apply]

theorem hardyEmbedding_pure : hardyEmbedding (Sz (false,I)) = petersson.pure := by
  rw [hardyEmbedding_sample,sample0,show J • I = I by apply UpperHalfPlane.ext; simp [coe_J_smul],wave_I]

theorem infinity_continuous : Continuous (fun p : G ℝ × Hardy => infinityAction p.1 p.2) := by
  apply hardyEmbedding.isometry.isEmbedding.continuous_iff.mpr
  have h : Continuous realInc := join_cont.comp (continuous_id.prodMk continuous_const)
  have H := petersson.joint.comp
    ((h.comp (show Continuous (fun p : G ℝ × Hardy => p.1) from continuous_fst)).prodMk (hardyEmbedding.continuous.comp continuous_snd))
  have he (k : G ℝ) (v : petersson.H) : petersson.archRep k v = petersson.π (realInc k) v := rfl
  change Continuous (fun p : G ℝ × Hardy => hardyEmbedding (infinityAction p.1 p.2))
  simp only [hardyEmbedding_intertwines,he]
  exact H

theorem infinity_irreducible (W : Submodule ℂ Hardy) (hc : IsClosed (W : Set Hardy))
    (hw : ∀ g : G ℝ, ∀ v ∈ W, infinityAction g v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let T := hardyEmbedding.toLinearMap
  have hinj : Function.Injective T := hardyEmbedding.injective
  have he : Submodule.map T ⊤ = petersson.realCyclic := by
    apply le_antisymm
    · rintro _ ⟨x,_,rfl⟩
      exact hardyEmbedding_mem x
    · intro v hv
      refine ⟨toSzego ⟨v,hv⟩,Submodule.mem_top,?_⟩
      exact congrArg Subtype.val (toSzego.symm_apply_apply ⟨v,hv⟩)
  have he' : Submodule.map T ⊤ = petersson.localSpace realInc.range :=
    he.trans petersson.realCyclic_eq_local
  have hs : petersson.Stable realInc.range (Submodule.map T W) := by
    rintro _ ⟨g,rfl⟩ _ ⟨v,hv,rfl⟩
    exact ⟨infinityAction g v,hw g v hv,hardyEmbedding_intertwines g v⟩
  have hclosed : IsClosed ((Submodule.map T W : Submodule ℂ petersson.H) : Set petersson.H) :=
    hardyEmbedding.isometry.isClosedEmbedding.isClosedMap _ hc
  have hsub : Submodule.map T W ≤ petersson.localSpace realInc.range := by
    rw [← he']
    exact Submodule.map_mono le_top
  rcases petersson.local_irreducible realInc.range unique_type real_support _ hclosed hs hsub with h|h
  · left
    apply Submodule.map_injective_of_injective hinj
    rwa [Submodule.map_bot]
  · right
    apply Submodule.map_injective_of_injective hinj
    exact h.trans he'.symm

end
end Level23.Adelic.Automorphic
