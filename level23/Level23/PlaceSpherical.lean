module
public import Level23.PlaceIwahori
public import Level23.LocalInvariant

/-! The Weyl cells vanish at 23. At every place the remaining coefficients reduce to diagonal powers. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic
noncomputable section

local instance (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

variable {v : Place}

def fromPadic (v : Place) :=
  Units.map (pad v).symm.toAlgEquiv.toRingEquiv.toMonoidHom

theorem toPadic_fromPadic (r : (localRing v)ˣ) : toPadic v (fromPadic v r) = r :=
  Units.ext ((pad v).apply_symm_apply _)

namespace Automorphic.Form
variable (B : Form)

theorem coeff_cell (r : (v.adicCompletion ℚ)ˣ) (k l : levelP v) (g : G (localRing v)) :
    B.localCoeff v (scalar2 (toPadic v r) * k.val * g * l.val) =
      omegaP v r * B.localCoeff v g := by
  rw [B.coeff_right v _ _ l.property,mul_assoc,B.coeff_center,B.coeff_left v _ _ k.property]

theorem coeff_weyl23 (t : (localRing place23)ˣ) :
    B.localCoeff place23 (scale t 1 * weylP place23) = 0 := by
  let k := scale (-1 : (localRing place23)ˣ) 1
  let g := scale t 1 * weylP place23
  have hk : k ∈ levelP place23 := scale_levelP _ (by simp)
  have he : g * k = scalar2 (toPadic place23 (-1)) * (k * g) := by
    have hu : toPadic place23 (-1) = -1 := by
      apply Units.ext
      simp [toPadic]
    rw [hu,scalar2_scaleP]
    unfold g k
    rw [mul_assoc,weylP_scale,← mul_assoc,← scale_mulP,← mul_assoc,← mul_assoc,
      ← scale_mulP,← scale_mulP]
    simp
  have h := B.coeff_right place23 g k hk
  rw [he,B.coeff_center,B.coeff_left _ _ _ hk,omegaP,omega_ramified,neg_one_mul] at h
  exact CharZero.neg_eq_self_iff.mp h

theorem coeff_cartan (hv : v ≠ place23) (g : G (localRing v)) :
    ∃ (r : (v.adicCompletion ℚ)ˣ) (n : ℕ) (k l : levelP v),
      g = scalar2 (toPadic v r) * k.val * scale (uniformizer v ^ n) 1 * l.val ∧
      B.localCoeff v g = omegaP v r * B.localCoeff v (scale (uniformizer v ^ n) 1) := by
  obtain ⟨u,n,k,l,he⟩ := cartan hv g
  refine ⟨fromPadic v u,n,k,l,by rw [toPadic_fromPadic,he],?_⟩
  rw [← B.coeff_cell _ k l,toPadic_fromPadic,he]

theorem coeff_iwahori (g : G (localRing place23)) :
    ∃ (r : (place23.adicCompletion ℚ)ˣ) (n : ℤ) (k l : levelP place23) (w : Bool),
      g = scalar2 (toPadic place23 r) * k.val * scale (uniformizer place23 ^ n) 1 *
        (if w then weylP place23 else 1) * l.val ∧
      B.localCoeff place23 g =
        if w then 0 else omegaP place23 r *
          B.localCoeff place23 (scale (uniformizer place23 ^ n) 1) := by
  obtain ⟨u,n,k,l,w,he⟩ := iwahori g
  refine ⟨fromPadic place23 u,n,k,l,w,by rw [toPadic_fromPadic,he],?_⟩
  have he' := B.coeff_cell (fromPadic place23 u) k l
    (scale (uniformizer place23 ^ n) 1 * (if w then weylP place23 else 1))
  rw [toPadic_fromPadic,← mul_assoc,← he] at he'
  cases w <;> simpa [B.coeff_weyl23] using he'

end Automorphic.Form
end
end Level23.Adelic
