module
public import Level23.UnitaryFactor
public import Level23.PlaceLevel

/-! Local irreducibility and restricted products at rational primes. -/
@[expose] public section
open scoped Classical
namespace Level23.Adelic.Automorphic
noncomputable section

theorem place_support (v : Place) : Form.LocalSupport (embedP v).range :=
  Form.LocalSupport.finite (embedP_real v) (embedP_split v)

namespace Form
variable (B : Form)

def localCoeff (v : Place) (g : G (localRing v)) : ℂ := B.unitCoeff (embedP v g)

theorem local_one (v : Place) (g : G (localRing v)) (hg : g ∈ levelP v) :
    B.localCoeff v g = 1 := by
  rw [localCoeff,unitCoeff,B.fixedP v g hg]
  exact div_self B.self_ne_zero

theorem prime_factor (h : B.SimpleType) (v : Place) (g : G (localRing v))
    (x : G A) (hx : ∀ s, Commute (embedP v s) x) :
    B.unitCoeff (embedP v g * x) = B.localCoeff v g * B.unitCoeff x := by
  apply B.unitCoeff_factor (embedP v).range h (place_support v) _ (show embedP v g ∈ _
    from ⟨g,rfl⟩) x
  rintro _ ⟨s,rfl⟩
  exact hx s

theorem finite_product (h : B.SimpleType) (g : G F)
    (L : List Place) (hn : L.Nodup) :
    B.unitCoeff (inc (L.map fun v => singleP v (atP v g)).prod) =
      (L.map fun v => B.localCoeff v (atP v g)).prod := by
  induction L with
  | nil => simp [unitCoeff_one]
  | cons v L ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons,List.prod_cons,map_mul]
    rw [← ih hn.2]
    apply B.prime_factor h v (atP v g)
    intro s
    rw [map_list_prod]
    apply Commute.list_prod_right
    intro m hm
    simp only [List.mem_map] at hm
    obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := hm
    exact embedP_commute (v := v) (w := w) (fun e => hn.1 (e ▸ hw)) s (atP w g)

end Form
end
end Level23.Adelic.Automorphic
