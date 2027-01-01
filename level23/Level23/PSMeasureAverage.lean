module
public import Level23.PSMeasureCosets
public import Level23.PSMeasureSwap

/-! Integration on GL₂(ℤₚ) expressed through the two Bruhat cells. -/
@[expose] public section
open NumberField MeasureTheory MeasureTheory.Measure Topology Filter
open scoped Classical ENNReal ComplexConjugate
namespace Level23.Adelic.Principal
open Orbit
noncomputable section

local instance instPrimePSMeasureCosets (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩


variable (v : Place)
local instance secCountKavg (v : Place) : SecondCountableTopology (G (localRing v)) :=
  (embedP_isClosedEmbedding v).isEmbedding.secondCountableTopology

def iwIntegral (f : G (localRing v) → ℂ) : ℂ :=
  ∫ k in (iw v : Set (G (localRing v))), f k ∂haarK v

theorem cell_int (f : G (localRing v) → ℂ) (i : Labels v) :
    (∫ x in cell v i, f x ∂haarK v) = iwIntegral v (fun k => f (rep v i * k)) := by
  let L := (Homeomorph.mulLeft (rep v i)).toMeasurableEquiv
  have he := L.measurableEmbedding.setIntegral_map (μ := haarK v) f (cell v i)
  change (∫ x in cell v i, f x ∂((haarK v).map (rep v i * ·))) =
    ∫ x in (rep v i * ·) ⁻¹' cell v i, f (rep v i*x) ∂haarK v at he
  rw [IsMulLeftInvariant.map_mul_left_eq_self,show (rep v i * ·) ⁻¹' cell v i = iw v by
    ext x; simp [cell]] at he
  exact he

def Law (f : G (localRing v) → ℂ) : Prop :=
  ∀ b : G (localRing v), b 1 0 = 0 → ∀ g, f (b*g) = ((‖b 0 0‖ : ℂ) / (‖b 1 1‖ : ℂ)) * f g

theorem Law.right {v : Place} {f : G (localRing v) → ℂ} (h : Law v f)
    (g : G (localRing v)) : Law v (fun x => f (x*g)) := by
  intro b hb x
  simp only [mul_assoc,h b hb]

theorem avg_iw (f : G (localRing v) → ℂ) (hc : Continuous f) (ht : Law v f) :
    avgK v f = iwIntegral v f +
      (prime v : ℂ) * iwIntegral v (fun x => f (weylP v*x)) := by
  have hi (i : Labels v) : IntegrableOn f (cell v i) (haarK v) :=
    hc.continuousOn.integrableOn_compact (cell_compact v i)
  have he (i : Residue v) :
      iwIntegral v (fun k => f (rep v (some i) * k)) =
        iwIntegral v (fun x => f (weylP v*x)) := by
    have hu : (upper (i.val : localRing v)) 1 0 = 0 := rfl
    simp only [rep,mul_assoc,ht _ hu]
    simp [upper]
  rw [avgK,cells_cover,integral_iUnion_fintype (fun i => (cell_open v i).measurableSet)
    (cell_disjoint v) hi,Fintype.sum_option]
  simp_rw [cell_int,he]
  simp [rep,Residue]

theorem iw_affine (f : G (localRing v) → ℂ) :
    iwIntegral v (fun k => f (k * affine v)) =
      iwIntegral v (fun k => f (affine v * k)) := by
  apply swap_integral (haarK v) _ (iw_open v) (iw_compact v) ⟨1,(iw v).one_mem⟩
  intro x
  change x * affine v ∈ iw v ↔ affine v * x ∈ iw v
  simpa only [mul_assoc,mul_inv_cancel,mul_one] using (iw_swap v (x * affine v)).symm

theorem affine_laws (f : G (localRing v) → ℂ) (ht : Law v f) (x : G (localRing v)) :
    f (affine v * x) = (prime v : ℂ) * f (weylP v * x) ∧
    f (weylP v * (affine v * x)) = (prime v : ℂ)⁻¹ * f x := by
  constructor
  · rw [affine,weylP_scale,mul_assoc,ht _ (by simp [scale])]
    simp [scale,uniformizer_val,Padic.norm_p]
  · rw [← mul_assoc,affine,← mul_assoc,weylP_mul_self,one_mul,ht _ (by simp [scale])]
    simp [scale,uniformizer_val,Padic.norm_p]

theorem avg_affine (f : G (localRing v) → ℂ) (hc : Continuous f) (ht : Law v f) :
    avgK v (fun x => f (x * affine v)) = avgK v f := by
  have hi := iw_affine v (fun x => f (weylP v * x))
  simp only [← mul_assoc] at hi
  rw [avg_iw v (fun x => f (x * affine v)) (hc.comp (continuous_id.mul continuous_const))
    (ht.right _),avg_iw v f hc ht]
  rw [iw_affine v f,hi]
  have h₁ := fun x => (affine_laws v f ht x).1
  have h₂ (x) : f (weylP v * affine v * x) = (prime v : ℂ)⁻¹ * f x := by
    rw [mul_assoc]; exact (affine_laws v f ht x).2
  simp only [iwIntegral,h₁,h₂,integral_const_mul]
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr
    (Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero),add_comm]

end
end Level23.Adelic.Principal
