module
public import Level23.AutomorphicQuotient

/-! Every vector in the cyclic representation and in its irreducible
quotient has an open stabilizer under GL₂ of the finite adeles. -/
@[expose] public section

open Topology Filter
namespace Level23.Adelic.Automorphic
noncomputable section

def inc : G F →* G A where
  toFun k := join 1 k
  map_one' := Units.ext paired_one
  map_mul' k l := by
    apply Units.ext
    change paired 1 (k*l) = paired 1 k * paired 1 l
    rw [paired_mul,one_mul]

abbrev finite : Representation ℂ (G F) Q := π.comp inc

theorem smooth (f : space) : ∀ᶠ k in 𝓝 (1 : G F), action (inc k) f = f := by
  suffices ∀ᶠ k in 𝓝 (1 : G F), regular (inc k) f.val = f.val by
    filter_upwards [this] with k hk
    exact Subtype.ext hk
  apply Cyclic.orbit_induction regular lift
    (P := fun h => ∀ᶠ k in 𝓝 (1 : G F), regular (inc k) h = h) _ _ _ _ f
  · intro g
    have hc : Continuous (fun k : G F => (finitePart g)⁻¹ * k * finitePart g) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hn : ∀ᶠ k in 𝓝 (1 : G F), (finitePart g)⁻¹ * k * finitePart g ∈ K1 :=
      (hc.tendsto 1).eventually (K1_open.eventually_mem (by simp))
    filter_upwards [hn] with k hk
    funext x
    change lift (x * join 1 k * g) = lift (x*g)
    have h := right (x*g) (g⁻¹ * join 1 k * g) (by simp) (by simpa using hk)
    simpa only [mul_assoc,mul_inv_cancel_left] using h
  · exact Eventually.of_forall fun _ => map_zero _
  · intro a b ha hb
    filter_upwards [ha,hb] with k h1 h2
    rw [map_add,h1,h2]
  · intro c a ha
    filter_upwards [ha] with k hk
    rw [map_smul,hk]

theorem quotient_smooth (w : Q) : ∀ᶠ k in 𝓝 (1 : G F), finite k w = w := by
  obtain ⟨f,rfl⟩ := surjective w
  filter_upwards [smooth f] with k hk
  exact (intertwines (inc k) f).symm.trans (congrArg project hk)

set_option backward.isDefEq.respectTransparency false in
theorem kernel_nhds [FiniteDimensional ℂ Q] : (finite.ker : Set (G F)) ∈ 𝓝 1 := by
  let b := Module.finBasis ℂ Q
  have he := eventually_all.mpr (fun i => quotient_smooth (b i))
  filter_upwards [he] with k hk
  exact b.ext (show ∀ i, finite k (b i) = (1 : Module.End ℂ Q) (b i) from hk)

end
end Level23.Adelic.Automorphic
