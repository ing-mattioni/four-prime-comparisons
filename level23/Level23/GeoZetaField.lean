module
public import Level23.GeoZetaDiscr
public import Level23.GeoZetaMain

/-! The scale read from the cubic field equals the one obtained on
the line and plane. The residue gives a class number formula for the
special value of the plane factor. -/
@[expose] public section
open NumberField NumberField.InfinitePlace NumberField.Units Complex Filter Topology
open Level23.Reciprocity
namespace Level23.Artin.CubicFamily
noncomputable section

def dedekindScale (K : Type) [Field K] [NumberField K] (s : ℂ) :=
  ((NumberField.discr K).natAbs : ℂ) ^ (s/2) *
    (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K)

theorem scale_eq_dedekind (m : Parameter) : fieldScale m = dedekindScale (Geom.F m) := by
  funext s
  rw [fieldScale,dedekindScale,Geom.field_discriminant,
    (Geom.signature m).1,(Geom.signature m).2,pow_one,pow_one]
  rw [Real.sqrt_eq_rpow,← cpow_mul_ofReal_nonneg (Nat.cast_nonneg _)]
  rw [ofReal_natCast,ofReal_div,ofReal_one,ofReal_ofNat,show (1:ℂ)/2 * s = s/2 by ring]
  rfl

namespace CubicZeta

variable {m : Parameter} (z : CubicZeta m)
include z

theorem completed_ideals {s : ℂ} (hs : 1 < s.re) :
    fieldCompleted m s = dedekindScale (Geom.F m) s * dedekindZeta (Geom.F m) s := by
  rw [z.completion s hs,scale_eq_dedekind]

theorem class_number_formula :
    ordinary m (disc m) (level m) 1 =
      ((2 * Real.pi * regulator (Geom.F m) * classNumber (Geom.F m) /
        Real.sqrt (level m) : ℝ) : ℂ) := by
  have ht : torsionOrder (Geom.F m) = 2 := by
    apply torsionOrder_eq_two_of_odd_finrank
    rw [Geom.finrank]
    decide
  have ha : |(NumberField.discr (Geom.F m) : ℝ)| = (level m : ℝ) := by
    change _ = ((disc m).natAbs : ℝ)
    rw [Geom.field_discriminant,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [z.special_value,dedekindZeta_residue_def,ht,ha,
    (Geom.signature m).1,(Geom.signature m).2,pow_one,pow_one,Nat.cast_ofNat]
  congr 1
  ring

theorem positive :
    0 < (ordinary m (disc m) (level m) 1).re := by
  rw [z.special_value,ofReal_re]
  exact dedekindZeta_residue_pos _

theorem unique_continuation {Z Λ : ℂ → ℂ} (hz : Meromorphic Z) (hl : Meromorphic Λ)
    (hZ : ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta (Geom.F m) s)
    (hΛ : ∀ s : ℂ, 1 < s.re → Λ s = dedekindScale (Geom.F m) s * Z s) :
    normal Z = normal (fieldZeta m) ∧ normal Λ = normal (fieldCompleted m) := by
  refine ⟨normal_unique hz z.continuation.ordinary (b := 1) ?_,
    normal_unique hl z.continuation.completed (b := 1) ?_⟩
  · intro s hs
    rw [hZ _ hs,z.factorization _ hs,fieldZeta]
  intro s hs
  rw [hΛ _ hs,hZ _ hs,z.completed_ideals hs]

theorem factorization_germs {Z Λ : ℂ → ℂ} (hz : Meromorphic Z) (hl : Meromorphic Λ)
    (hZ : ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta (Geom.F m) s)
    (hΛ : ∀ s : ℂ, 1 < s.re → Λ s = dedekindScale (Geom.F m) s * Z s)
    (s : ℂ) :
    Z =ᶠ[𝓝[≠] s] riemannZeta * ordinary m (disc m) (level m) ∧
    Λ =ᶠ[𝓝[≠] s] completedRiemannZeta * complete m (disc m) (level m) := by
  obtain ⟨ho,hc⟩ := z.unique_continuation hz hl hZ hΛ
  have a := (normal_germ hz s).symm
  have b := (normal_germ hl s).symm
  rw [ho] at a
  rw [hc] at b
  exact ⟨a.trans (normal_germ z.continuation.ordinary s),
    b.trans (normal_germ z.continuation.completed s)⟩

end CubicZeta
end
end Level23.Artin.CubicFamily
