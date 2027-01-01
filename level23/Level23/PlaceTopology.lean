module
public import Level23.PlaceEmbedding

/-! Continuity of the splitting at a single finite place. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic
noncomputable section

local instance (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

theorem atP_cont (v : Place) : Continuous (atP v) := by
  have hp : Continuous (pv v) :=
    (pad v).continuous.comp (RestrictedProduct.continuous_eval v)
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_matrix fun i j => hp.comp (Units.continuous_val.matrix_elem i j)
  · exact continuous_matrix fun i j => hp.comp (Units.continuous_coe_inv.matrix_elem i j)

theorem PlaceMatrix.datum_cont (v : Place) : Continuous (datum v) := by
  let R (w : Place) := w.adicCompletion ℚ
  let T (w : Place) : Set (R w) := w.adicCompletionIntegers ℚ
  let S : Set Place := {v}ᶜ
  let f (z : localRing v) : RestrictedProduct R T (𝓟 S) :=
    ⟨fun w => datum v z w,by
      rw [eventually_principal]
      intro w hw
      change w ≠ v at hw
      change RestrictedProduct.single (fun u : Place => u.adicCompletionIntegers ℚ)
        v ((pad v).symm z) w ∈ w.adicCompletionIntegers ℚ
      rw [RestrictedProduct.single_eq_of_ne _ _ hw]
      exact zero_mem _⟩
  have hc : Continuous f := by
    refine RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr ?_
    intro w
    change Continuous (fun z : localRing v =>
      RestrictedProduct.single (fun u : Place => u.adicCompletionIntegers ℚ)
        v ((pad v).symm z) w)
    by_cases hw : w = v
    · subst w
      simp only [RestrictedProduct.single_eq_same]
      exact (pad v).symm.continuous
    · simp only [RestrictedProduct.single_eq_of_ne _ _ hw]
      exact continuous_const
  have h : cofinite ≤ 𝓟 S := by simp [S]
  exact (RestrictedProduct.continuous_inclusion (R := R) (A := T) h).comp hc

theorem PlaceMatrix.put_cont (v : Place) : Continuous (put v) := by
  apply continuous_matrix
  intro i j
  change Continuous fun M : Mat (localRing v) =>
    (1 : Mat F) i j + datum v ((M-1) i j)
  exact continuous_const.add ((datum_cont v).comp ((continuous_id.sub continuous_const).matrix_elem i j))

theorem singleP_cont (v : Place) : Continuous (singleP v) := by
  apply Units.continuous_iff.mpr
  exact ⟨(PlaceMatrix.put_cont v).comp Units.continuous_val,
    (PlaceMatrix.put_cont v).comp Units.continuous_coe_inv⟩

theorem embedP_cont (v : Place) : Continuous (embedP v) :=
  join_cont.comp (continuous_const.prodMk (singleP_cont v))

theorem embedP_isClosedEmbedding (v : Place) : Topology.IsClosedEmbedding (embedP v) := by
  have he : Function.LeftInverse ((atP v) ∘ finitePart) (embedP v) := fun g => by
    rw [Function.comp_apply,finite_embedP,atP_self]
  exact he.isClosedEmbedding ((atP_cont v).comp finite_cont) (embedP_cont _)

end
end Level23.Adelic
