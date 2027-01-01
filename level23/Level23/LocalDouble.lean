module
public import Level23.LocalAction
public import Level23.PlaceUniform

/-! Explicit disjoint local Hecke cosets with the conductor-one variant at 23. -/
@[expose] public section
open NumberField Matrix.GeneralLinearGroup OMA.Mo131814
open scoped MatrixGroups Classical
namespace Level23.Adelic.Orbit
open Automorphic
noncomputable section

variable (v : Place)
local instance (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

abbrev firstIndex := base (prime v) (hpv v)

theorem prime_base : primeShift v (firstIndex v) = scale (uniformizer v) 1 := by
  rw [primeShift,firstIndex,base_shift,scale_at]
  congr 1
  apply Units.ext
  change pv v (scalarP v).val = _
  rw [scalarP_val,map_natCast,uniformizer_val]

theorem adelic_double (x : G F) :
    x ∈ DoubleCoset.doubleCoset (shifts v (firstIndex v)) K1 K1 ↔
      ∃! i : Ixp v, (shifts v i)⁻¹ * x ∈ K1 := by
  simp only [shifts, mul_inv_rev, inv_inv, mul_assoc]
  rw [← double_coset, DoubleCoset.mem_doubleCoset, DoubleCoset.mem_doubleCoset]
  have he (a b m : G F) : a * (centerP v * m) * b = centerP v * (a * m * b) := by
    rw [← mul_assoc a,centerP,scalar2,← scalar_commute,mul_assoc,mul_assoc,mul_assoc]
  simp only [he, inv_mul_eq_iff_eq_mul, firstIndex]

def localSupport := DoubleCoset.doubleCoset (scale (uniformizer v) 1) (levelP v) (levelP v)

def localCoset (i : Ixp v) : Set (G (localRing v)) :=
  ((primeShift v i)⁻¹ * ·) ⁻¹' (levelP v : Set (G (localRing v)))

theorem local_coset_iff (i : Ixp v) (x : G (localRing v)) :
    x ∈ localCoset v i ↔ (shifts v i)⁻¹ * singleP v x ∈ K1 := by
  rw [K1_iff_levelP]
  constructor
  · intro hx w
    rw [map_mul,map_inv]
    by_cases hw : w = v
    · subst w
      rw [atP_self]
      exact hx
    rw [atP_ne hw,mul_one]
    exact (levelP w).inv_mem (shift_away v i hw)
  intro h
  specialize h v
  rwa [map_mul,map_inv,atP_self] at h

theorem local_disjoint {i j : Ixp v} (h : i ≠ j) :
    Disjoint (localCoset v i) (localCoset v j) := by
  refine Set.disjoint_left.mpr fun x hi hj => ?_
  rw [local_coset_iff,shifts,mul_inv_rev,inv_inv,mul_assoc] at hi hj
  have hi' : (centerP v)⁻¹ * singleP v x ∈ coset (prime v) (hpv v) i := hi
  exact Set.disjoint_left.mp (disjoint_cosets (prime v) (hpv v) h) hi' hj

theorem local_double (x : G (localRing v)) :
    x ∈ localSupport v ↔ ∃! i : Ixp v, x ∈ localCoset v i := by
  rw [localSupport,← prime_base,DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨i,hi,_⟩ := (adelic_double v
      (singleP v a * shifts v (firstIndex v) * singleP v b)).mp
      (DoubleCoset.mem_doubleCoset.mpr ⟨_,ha,_,hb,rfl⟩)
    have h := atP_mem v hi
    simp only [map_mul,map_inv,atP_self] at h
    refine ⟨i,h,fun j hj => ?_⟩
    by_contra hn
    exact Set.disjoint_left.mp (local_disjoint v hn) hj h
  · simp only [local_coset_iff,← adelic_double,DoubleCoset.mem_doubleCoset]
    rintro ⟨a,ha,b,hb,he⟩
    refine ⟨_,atP_mem v ha,_,atP_mem v hb,?_⟩
    simpa only [map_mul,atP_self,primeShift] using congrArg (atP v) he

theorem local_cover : localSupport v = ⋃ i, localCoset v i := by
  ext x
  rw [local_double,Set.mem_iUnion]
  constructor
  · exact fun h => h.exists
  rintro ⟨i,hi⟩
  refine ⟨i,hi,fun j hj => ?_⟩
  by_contra hn
  exact Set.disjoint_left.mp (local_disjoint v hn) hj hi

end
end Level23.Adelic.Orbit
