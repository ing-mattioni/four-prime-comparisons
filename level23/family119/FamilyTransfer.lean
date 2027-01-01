import ClassTransfer
import Level23.FamSystem

/-! Discharge the exact class field theory input over the imaginary quadratic subfield. -/
namespace Level23.Artin.CubicFamily

theorem transfer (m : Parameter) : HasClassTransfer m := by
  let _ := imaginary m
  obtain ⟨ψ,hψ,hi⟩ := induced m
  obtain ⟨c,hc⟩ := Level23.Inductor.unramified_reciprocity (E m) ψ
    (Level23.Inductor.family_unramified m ψ)
  refine ⟨ψ,hψ,hi,c,fun U Q hQ ho σ hσ => ?_⟩
  rw [classValue_place]
  exact hc U Q hQ ho σ hσ

theorem family_system (m : Parameter) : System m := system_of_transfer (transfer m)

end Level23.Artin.CubicFamily
