module
public import Level23.UnitaryPrime
public import Level23.UnitarySplit
public import Level23.PlaceFactors
public import Level23.PeterssonSimple

/-!
The normalized Petersson coefficient factors over the real place and
all rational primes. Its local factors are coefficients in the
irreducible Hilbert cyclic subspaces at those places.
-/
@[expose] public section
open scoped Classical
namespace Level23.Adelic.Automorphic
open Form
noncomputable section

namespace Form
variable (B : Form)
theorem finite_coeff (h : B.SimpleType) (g : G F) (s : Finset Place)
    (hs : ∀ v, v ∉ s → atP v g ∈ levelP v) :
    B.unitCoeff (inc g) = ∏ v ∈ s, B.localCoeff v (atP v g) := by
  obtain ⟨k,hk⟩ := finite_factor_of (g := g) s.toList s.nodup_toList
    (by simpa using hs)
  have he := B.finite_product h g s.toList s.nodup_toList
  rw [Finset.prod_map_toList] at he
  rw [← he]
  nth_rw 1 [hk]
  rw [map_mul,unitCoeff,unitCoeff,mul_act,vector_level]

theorem finite_hasProd (h : B.SimpleType) (g : G F) :
    HasProd (fun v => B.localCoeff v (atP v g)) (B.unitCoeff (inc g)) := by
  have hs : {v | atP v g ∉ levelP v}.Finite := finite_regular g
  let s := hs.toFinset
  have he (v) (hv : v ∉ s) : atP v g ∈ levelP v := by
    simpa [s] using hv
  rw [B.finite_coeff h g s he]
  exact hasProd_prod_of_ne_finset_one (fun v hv => B.local_one _ _ (he v hv))

theorem global_factor (h : B.SimpleType) (g : G A) :
    B.unitCoeff g = B.unitCoeff (realInc (arch g)) *
      ∏' v, B.localCoeff v (atP v (finitePart g)) := by
  rw [(B.finite_hasProd h (finitePart g)).tprod_eq]
  have he : realInc (arch g) * inc (finitePart g) = g := by
    rw [← join_parts (realInc _ * inc _)]
    simp [realInc,inc,join_parts]
  apply Eq.trans (congrArg B.unitCoeff he.symm)
  apply B.unitCoeff_factor realInc.range h real_support _ ⟨_,rfl⟩
  rintro _ ⟨a,rfl⟩
  exact inc_commutes a _
end Form

theorem global_matrix_coefficient (g : G A) :
    petersson.unitCoeff g = petersson.unitCoeff (realInc (arch g)) *
      ∏' v, petersson.localCoeff v (atP v (finitePart g)) :=
  petersson.global_factor unique_type g

/-- Closed invariant subspaces in a single factor of the Petersson representation. -/
def LocalSimple (S : Subgroup (G A)) : Prop :=
  petersson.vector ∈ petersson.localSpace S ∧ petersson.vector ≠ 0 ∧
  IsClosed (petersson.localSpace S : Set petersson.H) ∧
  petersson.Stable S (petersson.localSpace S) ∧
  ∀ W : Submodule ℂ petersson.H, IsClosed (W : Set petersson.H) →
    petersson.Stable S W → W ≤ petersson.localSpace S →
      W = ⊥ ∨ W = petersson.localSpace S

theorem local_simple (S : Subgroup (G A)) (h : LocalSupport S) : LocalSimple S :=
  ⟨petersson.local_vector S,petersson.vector_ne_zero,petersson.local_closed S,
    petersson.local_stable S,petersson.local_irreducible S unique_type h⟩

theorem local_simple_finite (v : Place) : LocalSimple (embedP v).range :=
  local_simple _ (place_support v)

theorem local_simple_infinite : LocalSimple realInc.range :=
  local_simple _ real_support

end
end Level23.Adelic.Automorphic
