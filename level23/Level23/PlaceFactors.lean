module
public import Level23.PlaceCenter

/-!
Every finite adelic matrix is a product of finitely many one-place
translations followed by a level element. The list of places can be
enlarged at will, with its order arbitrary and without repetitions.
-/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic
noncomputable section

local instance (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

theorem finite_regular (g : G F) : ∀ᶠ v in cofinite, atP v g ∈ levelP v := by
  have he (h : G F) : ∀ᶠ v in cofinite, ∀ i j, ‖atP v h i j‖ ≤ 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_int (h i j)
  filter_upwards [he g,he g⁻¹,show {place23}ᶜ ∈ (cofinite : Filter Place) by simp] with v h h' hv
  change v ≠ place23 at hv
  rw [levelP_away hv,integralP,← map_inv]
  exact ⟨h,h'⟩

theorem atP_product (g : G F) (L : List Place) (hn : L.Nodup) (v : Place) :
    atP v (L.map fun w => singleP w (atP w g)).prod =
      if v ∈ L then atP v g else 1 := by
  induction L with
  | nil => simp
  | cons w t ih =>
    obtain ⟨hw,ht⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.prod_cons,map_mul,ih ht]
    by_cases h : v = w
    · subst v; simp [atP_self,hw]
    · simp [atP_ne h,h]

theorem finite_factor_of {g : G F} (L : List Place) (hn : L.Nodup)
    (h : ∀ v, v ∉ L → atP v g ∈ levelP v) :
    ∃ k : K1, g = (L.map fun v => singleP v (atP v g)).prod * k.val := by
  let a := (L.map fun v => singleP v (atP v g)).prod
  have hm : a⁻¹ * g ∈ K1 := by
    refine (K1_iff_levelP _).mpr ?_
    intro v
    rw [map_mul,map_inv,show a = _ from rfl,atP_product g L hn v]
    split
    · rw [inv_mul_cancel]; exact (levelP v).one_mem
    · rename_i hv
      rw [inv_one,one_mul]; exact h v hv
  exact ⟨⟨_,hm⟩,(mul_inv_cancel_left _ _).symm⟩

theorem finite_factor (g : G F) :
    ∃ L : List Place, L.Nodup ∧ ∃ k : K1, g = (L.map fun v => singleP v (atP v g)).prod * k.val := by
  have hs : {v | atP v g ∉ levelP v}.Finite := finite_regular g
  let s := hs.toFinset
  refine ⟨s.toList,s.nodup_toList,finite_factor_of s.toList s.nodup_toList ?_⟩
  intro v hv
  simpa [s] using hv

end
end Level23.Adelic
