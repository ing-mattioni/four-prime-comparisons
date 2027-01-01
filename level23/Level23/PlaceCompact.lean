module
public import Level23.PlaceTopology
public import Level23.PlaceLevel

/-! Compact open subgroups at the individual places. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic
noncomputable section

local instance (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

theorem levelP_image (v : Place) : (levelP v : Set (G (localRing v))) = atP v '' K1 := by
  ext g
  constructor
  · exact fun hg => ⟨singleP v g,hg,atP_self _ _⟩
  · rintro ⟨g,hg,rfl⟩
    exact atP_mem v hg

theorem levelP_compact (v : Place) : IsCompact (levelP v : Set (G (localRing v))) := by
  rw [levelP_image]
  exact level_compact.image (atP_cont v)

theorem levelP_open (v : Place) : IsOpen (levelP v : Set (G (localRing v))) :=
  K1_open.preimage (singleP_cont v)

theorem Automorphic.Form.strongP (B : Automorphic.Form) (v : Place) (x : B.H) :
    Continuous (fun g : G (localRing v) => B.π (embedP v g) x) :=
  (B.strong x).comp (embedP_cont v)

end
end Level23.Adelic
