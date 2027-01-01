module
public import Level23.UnitaryFullAction

/-!
The chosen tensor decomposition is canonical relative to the cyclic vector.
It identifies insertion into a single slot with the original inclusion of
the corresponding local Hilbert space.
-/
@[expose] public section
open scoped Classical
namespace Level23.Adelic.Automorphic.Tensor
open Form
noncomputable section

def reference : Tuple :=
  (realVector 1,⟨base,Filter.Eventually.of_forall fun _ => rfl⟩)

theorem translated_one : translated 1 = reference := by
  refine Prod.ext ?_ (Subtype.ext (funext fun v => ?_))
  · simp [translated,reference]
  · simp [translated,reference,base]

theorem decomposition_reference :
    decomposition (pure reference) = scalar • petersson.vector := by
  rw [← translated_one,decomposition_translated,orbit,map_one]
  rfl

theorem translated_real (g : G ℝ) :
    translated (realInc g) = (realVector g,reference.2) := by
  refine Prod.ext ?_ (Subtype.ext (funext fun v => ?_))
  · change realVector (arch (join g 1)) = realVector g
    rw [arch_join]
  · change primeVector v (atP v (finitePart (join g 1))) = primeVector v 1
    rw [finite_join,map_one]

theorem translated_prime (v : Place) (g : G (localRing v)) :
    translated (embedP v g) = Restricted.replace reference v (primeVector v g) := by
  refine Prod.ext ?_ (Subtype.ext (funext fun w => ?_))
  · change realVector (arch (join 1 (singleP v g))) = realVector 1
    rw [arch_join]
  · change primeVector w (atP w (finitePart (join 1 (singleP v g)))) =
      Function.update base v (primeVector v g) w
    rw [finite_join]
    by_cases hw : w = v
    · subst w
      rw [atP_self,Function.update_self]
    · rw [atP_ne hw,Function.update_of_ne hw]
      rfl

private theorem eq_on_total {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s : Set V} (hs : Restricted.Total s) (T S : V →L[ℂ] H)
    (ht : ∀ x ∈ s, T x = S x) (x : V) : T x = S x := by
  have he := hs (T-S).ker (T-S).isClosed_ker fun y hy => sub_eq_zero.mpr (ht y hy)
  exact sub_eq_zero.mp (show x ∈ (T-S).ker from he.symm ▸ Submodule.mem_top)

theorem decomposition_real (x : Yreal) :
    decomposition (pure (x,reference.2)) = x.val := by
  obtain ⟨L,hL⟩ := Restricted.real_slot base_unit reference
  have hr : Restricted.Total (Set.range realVector) := by
    intro V hV hv
    exact real_total V hV fun g => hv (Set.mem_range_self g)
  let T := decomposition.toLinearIsometry.toContinuousLinearMap.comp L
  let S := Yreal.subtypeₗᵢ.toContinuousLinearMap
  have he (y) (hy : y ∈ Set.range realVector) : T y = S y := by
    obtain ⟨g,rfl⟩ := hy
    change decomposition (L (realVector g)) = orbit (realInc g)
    rw [hL,← translated_real]
    exact decomposition_translated _
  have hx := eq_on_total hr T S he x
  change decomposition (L x) = x.val at hx
  rw [hL] at hx
  exact hx

theorem decomposition_prime (v : Place) (x : Yp v) :
    decomposition (pure (Restricted.replace reference v x)) = x.val := by
  obtain ⟨L,hL⟩ := Restricted.finite_slot base_unit reference v
  have hp : Restricted.Total (Set.range (primeVector v)) := by
    intro V hV hv
    exact prime_total v V hV fun g => hv (Set.mem_range_self g)
  let T := decomposition.toLinearIsometry.toContinuousLinearMap.comp L
  let S := (Yp v).subtypeₗᵢ.toContinuousLinearMap
  have he (y) (hy : y ∈ Set.range (primeVector v)) : T y = S y := by
    obtain ⟨g,rfl⟩ := hy
    change decomposition (L (primeVector v g)) = orbit (embedP v g)
    rw [hL,← translated_prime]
    exact decomposition_translated _
  have hx := eq_on_total hp T S he x
  change decomposition (L x) = x.val at hx
  rw [hL] at hx
  exact hx

theorem decomposition_unique (T : Full ≃ₗᵢ[ℂ] Y)
    (ht : ∀ (g : G A) (x : Full), T (fullAction g x) = petersson.π g (T x))
    (h0 : T (pure reference) = scalar • petersson.vector) : T = decomposition := by
  have hs : Restricted.Total (Set.range fun g => pure (translated g)) := by
    intro W hc hw
    exact translated_total W hc fun g => hw (Set.mem_range_self g)
  apply LinearIsometryEquiv.ext
  intro x
  refine eq_on_total hs T.toLinearIsometry.toContinuousLinearMap
    decomposition.toLinearIsometry.toContinuousLinearMap ?_ x
  rintro _ ⟨g,rfl⟩
  have he : fullAction g (pure reference) = pure (translated g) := by
    rw [fullAction_pure,← translated_one,move_translated,mul_one]
  change T (pure (translated g)) = decomposition (pure (translated g))
  rw [← he,ht,full_intertwining,h0,decomposition_reference]

end
end Level23.Adelic.Automorphic.Tensor
