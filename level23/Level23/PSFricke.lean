module
public import Level23.PSFrickeConjugation
public import Level23.PSEigen
public import Level23.LocalRadial

/-! The conductor-one newvector after exchanging the two characters. -/
@[expose] public section
open NumberField MeasureTheory MeasureTheory.Measure Topology Filter
open scoped Classical ENNReal ComplexConjugate
namespace Level23.Adelic.Principal
open Orbit
noncomputable section

local instance instPrimePSFrickeLevel (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩


theorem affine_diagN (v : Place) (n : ℕ) :
    (affine v)⁻¹ * Orbit.diagN v n * affine v =
      scalar2 (uniformizer v ^ n) * (Orbit.diagN v n)⁻¹ := by
  rw [mul_assoc,inv_mul_eq_iff_eq_mul,← mul_assoc,eq_mul_inv_iff_mul_eq,
    Orbit.diagN,affine,scalar2_scaleP,← mul_assoc,← weylP_scale]
  simp only [mul_assoc,← scale_mulP,mul_one,one_mul]

namespace Param

theorem fricke_level (P : Param place23) (k : Mat place23) (hk : k ∈ levelP place23) :
    centre place23 k.det • P.π k (P.π (affine place23) P.unit) = P.π (affine place23) P.unit := by
  have he : k * affine place23 = affine place23 * (scalar2 k.det * opposite k) := by
    rw [opposite,← mul_assoc (scalar2 k.det),← map_mul,mul_inv_cancel,map_one,one_mul]; group
  have hc : P.π (scalar2 k.det) P.unit = centre place23 k.det • P.unit := by
    have hh := P.act_center (fromPadic place23 k.det) P.unit
    rw [toPadic_fromPadic] at hh
    exact hh
  have hs : centre place23 k.det ^ 2 = 1 :=
    omega_square (IdeleClassGroup.ofAdicCompletion ℤ ℚ place23 (fromPadic place23 k.det))
  rw [← P.act_mul,he,P.act_mul,P.act_mul,P.act_level _ (opposite_level k hk),
    hc,map_smul,smul_smul,← sq,hs,one_smul]

theorem fricke_shift (i : Orbit.Ixp place23) :
    centre place23 (Orbit.primeShift place23 i).det = 1 := by
  rcases i with ⟨_|j,h⟩
  · simp [OMA.Mo131814.heckeAllowed,prime23] at h
  change centre place23 (Orbit.primeShift place23 (Orbit.upIndex place23 j)).det = 1
  rw [Orbit.prime_up]
  have he : (upper (-(j.val : localRing place23)) * scale (uniformizer place23) 1).det =
      uniformizer place23 := by
    apply Units.ext
    rw [map_mul,Units.val_mul]
    simp [Matrix.det_fin_two,scale,upper]
  rw [he,centre_prime,ite_eq_left rfl]

theorem fricke_diag (n : ℕ) :
    centre place23 (Orbit.diagN place23 n).det = 1 := by
  have he : (Orbit.diagN place23 n).det = uniformizer place23 ^ n := by
    apply Units.ext
    simp [Orbit.diagN,Matrix.det_fin_two,scale]
  rw [he,map_pow,centre_prime,ite_eq_left rfl,one_pow]

end Param

end
end Level23.Adelic.Principal
