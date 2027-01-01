module
public import Level23.AutomorphicOrbit
public import Level23.LatticeSection

@[expose] public section
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped MatrixGroups
namespace Level23.Adelic
noncomputable section

theorem join_parts (x : G A) : join (arch x) (finitePart x) = x := by
  apply Units.ext
  ext i j : 2
  exact Prod.ext (real_arch (x i j)) rfl

theorem join_cont : Continuous (Function.uncurry join) := by
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_matrix fun i j =>
      (realInverse_cont.comp ((Units.continuous_val.matrix_elem i j).comp continuous_fst)).prodMk
        ((Units.continuous_val.matrix_elem i j).comp continuous_snd)
  · exact continuous_matrix fun i j =>
      (realInverse_cont.comp ((Units.continuous_coe_inv.matrix_elem i j).comp continuous_fst)).prodMk
        ((Units.continuous_coe_inv.matrix_elem i j).comp continuous_snd)

theorem finite_second : SecondCountableTopology F := by
  let _ : Countable Place := Rat.HeightOneSpectrum.primesEquiv.injective.countable
  have hc (v : Place) : SecondCountableTopology (v.adicCompletion ℚ) := by
    let _ : Fact (prime v).Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
    exact (pad v).toHomeomorph.isEmbedding.secondCountableTopology
  let U := fun q : ℚ => {x : F | x - qf q ∈ integers}
  have c (q : ℚ) : SecondCountableTopology (U q) := by
    have H : IsCompact (U q) := (Homeomorph.subRight (qf q)).isCompact_preimage.mpr integers_compact
    have := isCompact_iff_compactSpace.mp H
    let f : U q → ∀ v : Place, v.adicCompletion ℚ := fun x => x.val
    have hf : Continuous f := RestrictedProduct.continuous_coe.comp continuous_subtype_val
    have hi : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
    exact (hf.isClosedEmbedding hi).isEmbedding.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun q => integer_open.preimage (continuous_id.sub continuous_const))
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (approx x)

scoped instance globalSecond : SecondCountableTopology (G A) := by
  let _ := finite_second
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → F))
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have hs (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
      [T1Space R] [SecondCountableTopology (Matrix (Fin 2) (Fin 2) R)] :
      SecondCountableTopology (G R) := by
    let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) R)ᵐᵒᵖ :=
      MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
    exact Units.isClosedEmbedding_embedProduct.isEmbedding.secondCountableTopology
  let _ := hs F
  let _ := hs ℝ
  have he : IsInducing (fun x : G A => (arch x,finitePart x)) :=
    IsInducing.of_comp (arch_cont.prodMk finite_cont) join_cont
      (by convert IsInducing.id (X := G A) using 1; funext; exact join_parts _)
  exact he.secondCountableTopology

scoped instance globalLoc : LocallyCompactSpace (G A) := by
  let _ := integers_compact.locallyCompactSpace_of_mem_nhds_of_addGroup
    (integer_open.mem_nhds integers.zero_mem)
  let _ : LocallyCompactSpace A := inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing ℚ × F))
  let _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → A))
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace

scoped instance globalMeas : MeasurableSpace (G A) := borel _
scoped instance globalBorel : BorelSpace (G A) := ⟨rfl⟩

end
end Level23.Adelic
