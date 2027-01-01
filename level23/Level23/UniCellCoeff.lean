module
public import Level23.UniCellDiag

/-! Local uniqueness for bi-level functions with central character, at
every finite place. Two independent Hecke equations suffice even for
mixed coefficients that need not be Hermitian. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section

local instance instPrimeCellCoeff (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

namespace SphericalData
open Orbit (diagN)
variable {v : Place} [Spec v] {φ ψ : G (localRing v) → ℂ} (S : SphericalData v φ)
include S

private theorem eq_bad (hv : bad v)
    (hl : ∀ g k, k ∈ levelP v → ψ (k*g) = ψ g)
    (hr : ∀ g k, k ∈ levelP v → ψ (g*k) = ψ g)
    (hc : ∀ t g, ψ (scalar2 t * g) = centre v t * ψ g)
    (he : ∀ n : ℕ, ψ (diagN v n) = φ (diagN v n))
    (hf : ∀ n : ℕ, ψ (diagN v n)⁻¹ = φ (diagN v n)⁻¹) (g : G (localRing v)) :
    ψ g = φ g := by
  obtain ⟨r,n,k,l,w,rfl⟩ := iwahori g
  rw [hr _ _ l.property,S.right _ _ l.property,mul_assoc,mul_assoc,hc,S.center,
    hl _ _ k.property,S.left _ _ k.property]
  cases w with
  | true =>
    simp only [ite_true,weyl_zero hv hl hr hc,weyl_zero hv S.left S.right S.center]
  | false =>
    simp only [Bool.false_eq_true,ite_false,mul_one]
    congr 1
    cases n with
    | ofNat m => simpa [diagN] using he m
    | negSucc m =>
      have hi : (diagN v (m+1))⁻¹ = scale (uniformizer v ^ Int.negSucc m) 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [diagN,scale,zpow_negSucc]
      rw [← hi,hf]

theorem eq_of_diagonal_bad (hv : bad v) (hi : ∀ g, φ g⁻¹ = conj (φ g))
    (hl : ∀ g k, k ∈ levelP v → ψ (k*g) = ψ g)
    (hr : ∀ g k, k ∈ levelP v → ψ (g*k) = ψ g)
    (hc : ∀ t g, ψ (scalar2 t * g) = centre v t * ψ g)
    (hi' : ∀ g, ψ g⁻¹ = conj (ψ g))
    (he : ∀ n : ℕ, ψ (diagN v n) = φ (diagN v n)) (g : G (localRing v)) :
    ψ g = φ g :=
  S.eq_bad hv hl hr hc he (fun n => by rw [hi',hi,he]) g

theorem unique (T : SphericalData v ψ) (h : φ 1 = ψ 1) (g : G (localRing v)) :
    φ g = ψ g := by
  by_cases hv : bad v
  · have hh (n : ℕ) := S.flip.on_diag T.flip (by simp [h]) n
    exact T.eq_bad hv S.left S.right S.center (S.on_diag T h)
      (fun n => (starRingEnd ℂ).injective (hh n)) g
  obtain ⟨r,n,k,l,rfl⟩ := cartan hv g
  rw [S.right _ _ l.property,T.right _ _ l.property,mul_assoc,S.center,T.center,
    S.left _ _ k.property,T.left _ _ k.property]
  exact congrArg (centre v r * ·) (S.on_diag T h n)

theorem scalar (T : SphericalData v ψ) (h : ψ 1 = 1) (g : G (localRing v)) :
    φ g = φ 1 * ψ g := S.unique (T.scale_by (φ 1)) (by simp [h]) g

end SphericalData
end
end Level23.Adelic.Uniform
