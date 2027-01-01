module
public import Level23.UniCellIw
public import Level23.UniCellSum

/-! Spherical equations for mixed matrix coefficients. Neither diagonal
normalization nor Hermitian symmetry is imposed on the two vectors. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section

local instance instPrimeCellData (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

structure SphericalData (v : Place) [Spec v] (φ : G (localRing v) → ℂ) : Prop where
  left : ∀ g k, k ∈ levelP v → φ (k*g) = φ g
  right : ∀ g k, k ∈ levelP v → φ (g*k) = φ g
  center : ∀ t g, φ (scalar2 t * g) = centre v t * φ g
  hecke : ∀ g, ∑ i : Ixp v, φ (g * primeShift v i) =
    (Real.sqrt (prime v) : ℂ) * eigen v * φ g
  dual : ∀ g, ∑ i : Ixp v, φ ((primeShift v i)⁻¹ * g) =
    conj ((Real.sqrt (prime v) : ℂ) * eigen v) * φ g

namespace SphericalData

variable {v : Place} [Spec v] {φ : G (localRing v) → ℂ}

theorem of_inverse
    (hl : ∀ g k, k ∈ levelP v → φ (k*g) = φ g)
    (hr : ∀ g k, k ∈ levelP v → φ (g*k) = φ g)
    (hc : ∀ t g, φ (scalar2 t * g) = centre v t * φ g)
    (hi : ∀ g, φ g⁻¹ = conj (φ g))
    (he : ∀ g, ∑ i : Ixp v, φ (g * primeShift v i) =
      (Real.sqrt (prime v) : ℂ) * eigen v * φ g) : SphericalData v φ := by
  refine ⟨hl,hr,hc,he,fun g => ?_⟩
  have hh := congrArg (conj : ℂ → ℂ) (he g⁻¹)
  rw [map_mul,hi,starRingEnd_self_apply] at hh
  simpa only [map_sum,← hi,mul_inv_rev,inv_inv] using hh

theorem flip (S : SphericalData v φ) :
    SphericalData v (fun g => conj (φ g⁻¹)) := by
  refine ⟨fun g k hk => ?_,fun g k hk => ?_,fun t g => ?_,fun g => ?_,fun g => ?_⟩
  · rw [mul_inv_rev,S.right _ _ ((levelP v).inv_mem hk)]
  · rw [mul_inv_rev,S.left _ _ ((levelP v).inv_mem hk)]
  · have hn : ‖centre v t‖ = 1 := Spec.ω_norm t
    have hu : conj (centre v t⁻¹) = centre v t := by
      apply mul_left_cancel₀ (show conj (centre v t) ≠ 0 by simp [norm_ne_zero_iff.mp
        (show ‖centre v t‖ ≠ 0 by rw [hn];norm_num)])
      rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,mul_comm,Complex.mul_conj,
        Complex.normSq_eq_norm_sq,hn]
      norm_num
    have hs : g⁻¹ * scalar2 t⁻¹ = scalar2 t⁻¹ * g⁻¹ :=
      (Matrix.GeneralLinearGroup.scalar_commute _ _).symm
    rw [mul_inv_rev,← map_inv,hs,S.center,map_mul,hu]
  · simp only [mul_inv_rev,← map_sum,S.dual,map_mul,starRingEnd_self_apply]
  · simp only [mul_inv_rev,inv_inv,← map_sum,S.hecke,map_mul]

theorem scale_by (S : SphericalData v φ) (c : ℂ) :
    SphericalData v (fun g => c * φ g) := by
  refine ⟨fun _ _ h => by rw [S.left _ _ h],fun _ _ h => by rw [S.right _ _ h],
    fun t g => by rw [S.center,mul_left_comm],fun g => ?_,fun g => ?_⟩
  · rw [← Finset.mul_sum,S.hecke,mul_left_comm]
  · rw [← Finset.mul_sum,S.dual,mul_left_comm]

theorem weyl_zero (hb : bad v)
    (hl : ∀ g k, k ∈ levelP v → φ (k*g) = φ g)
    (hr : ∀ g k, k ∈ levelP v → φ (g*k) = φ g)
    (hc : ∀ t g, φ (scalar2 t * g) = centre v t * φ g)
    (t : (localRing v)ˣ) : φ (scale t 1 * weylP v) = 0 := by
  obtain ⟨u,hu,hw⟩ := Spec.ω_bad hb
  let g := scale t 1 * weylP v
  have he : g * scale u 1 = scalar2 u * (scale u⁻¹ 1 * g) := by
    unfold g
    rw [mul_assoc,weylP_scale,← mul_assoc,← scale_mulP,scalar2_scaleP,← mul_assoc,
      ← scale_mulP,← mul_assoc,← scale_mulP]
    simp
  have hi : ‖(u⁻¹).val‖ = 1 := by simp [hu]
  have h := hr g _ (scale_levelP u hu)
  rw [he,hc,hl _ _ (scale_levelP _ hi),show centre v u = -1 from hw,neg_one_mul] at h
  exact CharZero.neg_eq_self_iff.mp h

end SphericalData
end
end Level23.Adelic.Uniform
