module
public import Level23.PSMeasureAverage

/-! The normalized integral of Borel densities is right invariant. -/
@[expose] public section
open NumberField MeasureTheory MeasureTheory.Measure Topology Filter
open scoped Classical ENNReal ComplexConjugate
namespace Level23.Adelic.Principal
open Orbit
noncomputable section

local instance instPrimePSMeasureAverage (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩


variable (v : Place)

def preserving : Subgroup (G (localRing v)) where
  carrier := {g | ∀ f : G (localRing v) → ℂ, Continuous f → Law v f →
    avgK v (fun k => f (k*g)) = avgK v f}
  one_mem' := by intro f _ _; simp
  mul_mem' {g h} hg hh := by
    intro f hc ht
    have he := hg (fun x => f (x*h)) (hc.comp (continuous_id.mul continuous_const)) (ht.right h)
    simp only [mul_assoc] at he
    exact he.trans (hh f hc ht)
  inv_mem' {g} hg := by
    intro f hc ht
    have he := hg (fun x => f (x*g⁻¹)) (hc.comp (continuous_id.mul continuous_const)) (ht.right g⁻¹)
    simpa only [mul_assoc,mul_inv_cancel,mul_one] using he.symm

theorem ints_preserving : ints v ≤ preserving v := by
  intro k hk f _ _
  exact avg_right v _ k hk

theorem center_preserving (r : (localRing v)ˣ) : scalar2 r ∈ preserving v := by
  intro f _ ht
  have he (k : G (localRing v)) : f (k*scalar2 r) = f k := by
    have hn : (‖r.val‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr r.ne_zero)
    rw [scalar2,← Matrix.GeneralLinearGroup.scalar_commute,← show scalar2 r =
      Matrix.GeneralLinearGroup.scalar (Fin 2) r from rfl,scalar2_scaleP,ht _ (by simp [scale])]
    simp [scale,hn]
  simp_rw [he]

theorem diag_preserving (n : ℤ) : scale (uniformizer v ^ n) 1 ∈ preserving v := by
  have h : affine v ∈ preserving v := avg_affine v
  have hd := (preserving v).mul_mem (ints_preserving v (weyl_ints v)) h
  rw [affine,← mul_assoc,weylP_mul_self,one_mul] at hd
  let T : (localRing v)ˣ →* G (localRing v) :=
    { toFun := fun u => scale u 1
      map_one' := by rw [← scalar2_scaleP,map_one]
      map_mul' := fun a b => by rw [← scale_mulP,one_mul] }
  change T (uniformizer v ^ n) ∈ _
  rw [map_zpow]
  exact (preserving v).zpow_mem hd n

theorem all_preserving (g : G (localRing v)) : g ∈ preserving v := by
  obtain ⟨r,n,k,l,w,h⟩ := iwahoriP g
  have hw : switchP v w ∈ ints v := by
    cases w
    · exact (ints v).one_mem
    exact weyl_ints v
  rw [h]
  exact (preserving v).mul_mem
    ((preserving v).mul_mem
      ((preserving v).mul_mem
        ((preserving v).mul_mem (center_preserving v r)
          (ints_preserving v (level_le_ints v k.property)))
        (diag_preserving v n))
      (ints_preserving v hw))
    (ints_preserving v (level_le_ints v l.property))

theorem avg_invariant (f : G (localRing v) → ℂ) (hc : Continuous f)
    (ht : ∀ b : G (localRing v), b 1 0 = 0 →
      ∀ g, f (b*g) = ((‖b 0 0‖ : ℂ) / (‖b 1 1‖ : ℂ)) * f g) (g : G (localRing v)) :
    avgK v (fun k => f (k*g)) = avgK v f :=
  all_preserving v g f hc ht

end
end Level23.Adelic.Principal
