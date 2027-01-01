module
public import Level23.LocalCosets
public import Level23.PeterssonSimple

/-! Local Hecke action on the actual unitary cyclic vector, including p = 23. -/
@[expose] public section
open NumberField Matrix.GeneralLinearGroup OMA.Mo131814
open scoped MatrixGroups Classical
namespace Level23.Adelic.Orbit
open Automorphic
noncomputable section

variable (v : Place)
local instance (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

def centralUnit : Aˣ where
  val := (1,(scalarP v).val)
  inv := (1,(scalarP v).inv)
  val_inv := Prod.ext (one_mul _) (scalarP v).val_inv
  inv_val := Prod.ext (one_mul _) (scalarP v).inv_val

theorem centralUnit_trivial : central (centralUnit v) = 1 := by
  let r := qPrime v
  let u := principalUnit r⁻¹ * centralUnit v
  have hf : finiteUnit u = 1 := by
    unfold u
    rw [map_mul,map_inv,map_inv]
    exact inv_mul_cancel _
  have hp : 0 < (realUnit u).val := by
    unfold u
    rw [map_mul,Units.val_mul]
    have he : (realUnit (centralUnit v)).val = 1 := by
      change archRing (1, (scalarP v).val) = _
      exact map_one (InfinitePlace.Completion.ringEquivRealOfIsReal
        (IsTotallyReal.isReal infinity))
    rw [he,mul_one]
    change 0 < archRing (inj _)
    rw [arch_inj]
    change 0 < (((prime v : ℚ)⁻¹ : ℚ) : ℝ)
    have := (hpv v).pos
    push_cast
    positivity
  have hc := arch_sign u hf
  rw [abs_of_pos hp,div_self (by exact_mod_cast hp.ne' : ((realUnit u).val : ℂ) ≠ 0)] at hc
  rwa [show central u = central (centralUnit v) by
    unfold u; rw [map_mul,central_principal,one_mul]] at hc

theorem centralUnit_inc : scalar2 (centralUnit v) = inc (centerP v) := by
  rw [← join_parts (scalar2 (centralUnit v))]
  change join _ _ = join 1 _
  congr 1
  · rw [show arch (scalar2 (centralUnit v)) = scalar2 (realUnit (centralUnit v)) from
      Matrix.GeneralLinearGroup.map_scalar _ _]
    have hr : realUnit (centralUnit v) = 1 :=
      Units.ext (map_one (InfinitePlace.Completion.ringEquivRealOfIsReal
        (IsTotallyReal.isReal infinity)))
    rw [hr,map_one]
  · exact Matrix.GeneralLinearGroup.map_scalar _ _

theorem shift_agrees (i : Ixp v) :
    (singleP v (primeShift v i))⁻¹ * shifts v i ∈ K1 := by
  rw [K1_iff_levelP]
  intro w
  rw [map_mul,map_inv]
  by_cases hw : w = v
  · subst w
    rw [atP_self,primeShift,inv_mul_cancel]
    exact (levelP v).one_mem
  rw [atP_ne hw,inv_one,one_mul]
  exact shift_away v i hw

variable (B : Automorphic.Form)

theorem shift_vector (i : Ixp v) :
    B.π (embedP v (primeShift v i)) B.vector =
    B.π (fixedShift (prime v) (hpv v) i) B.vector := by
  let k := (singleP v (primeShift v i))⁻¹ * shifts v i
  have hk : B.π (inc k) B.vector = B.vector :=
    B.vector_spec.level _ (arch_join _ _) (by
      change finitePart (join 1 k) ∈ K1
      rw [finite_join]
      exact shift_agrees v i)
  have he : B.π (inc (centerP v)) B.vector = B.vector := by
    rw [← centralUnit_inc,B.center]
    change central (centralUnit v) • B.vector = _
    rw [centralUnit_trivial,one_smul]
  have hx : embedP v (primeShift v i) * inc k =
      fixedShift (prime v) (hpv v) i * inc (centerP v) := by
    change inc (singleP v (primeShift v i)) * inc k =
      inc ((finiteRep (prime v) (hpv v) i.val)⁻¹) * inc (centerP v)
    rw [← map_mul,← map_mul,show singleP v (primeShift v i) * k = shifts v i by
      unfold k; group]
    rw [shifts,centerP,scalar2,scalar_commute]
  have hh := congrArg (fun x => B.π x B.vector) hx
  change B.π (_ * _) B.vector = B.π (_ * _) B.vector at hh
  rw [map_mul B.π,map_mul B.π] at hh
  change B.π (embedP v (primeShift v i)) (B.π (inc k) B.vector) =
    B.π (fixedShift (prime v) (hpv v) i) (B.π (inc (centerP v)) B.vector) at hh
  rwa [hk,he] at hh

theorem local_hecke :
    ∑ i : Ixp v, B.π (embedP v (primeShift v i)) B.vector =
      ((Real.sqrt (prime v) : ℂ) * (e (prime v) : ℂ)) • B.vector := by
  simp_rw [shift_vector]
  rw [B.vector_spec.eigen,all_primes]
  push_cast
  rfl

end
end Level23.Adelic.Orbit
