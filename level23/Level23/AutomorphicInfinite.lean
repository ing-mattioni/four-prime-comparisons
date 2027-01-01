module
public import Level23.AutomorphicKernel
public import Level23.AutomorphicSmooth

/-!
The irreducible quotient is infinite dimensional. In finite dimension its
finite adelic kernel would be open, hence contain the determinant-one group.
All translates in the Hecke equation at 5 would coincide, contradicting
the zero eigenvalue.
-/
@[expose] public section

open OMA.Mo131814
open scoped Classical
namespace Level23.Adelic.Automorphic
noncomputable section

theorem finite_rep_det (p : ℕ) (hp : p.Prime) (i j : Option (Fin p)) :
    (Orbit.finiteRep p hp i).det = (Orbit.finiteRep p hp j).det := by
  have hd (m : Option (Fin p)) : (Orbit.rep p hp m).det.val = (p : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    rw [← det_qReal,Orbit.rep,map_mul,qReal_modRat,map_mul,mod_det,one_mul,Rat.cast_natCast]
    exact heckeR_det p hp m
  have h : (Orbit.rep p hp i).det = (Orbit.rep p hp j).det :=
    Units.ext ((hd i).trans (hd j).symm)
  unfold Orbit.finiteRep qFinite glMap
  rw [Matrix.GeneralLinearGroup.map_det,Matrix.GeneralLinearGroup.map_det,h]

set_option backward.isDefEq.respectTransparency false

theorem same_shift_of_finite [FiniteDimensional ℂ Q]
    (p : ℕ) (hp : p.Prime) (i j : HeckeIndices p) :
    π (Orbit.fixedShift p hp i) = π (Orbit.fixedShift p hp j) := by
  change finite ((Orbit.finiteRep p hp i.val)⁻¹) = finite ((Orbit.finiteRep p hp j.val)⁻¹)
  apply (MonoidHom.div_mem_ker_iff finite).mp
  apply det_one_normal _ kernel_nhds
  rw [map_div,map_inv,map_inv,finite_rep_det p hp i.val j.val,div_eq_mul_inv,mul_inv_cancel]

theorem infinite : ¬FiniteDimensional ℂ Q := by
  intro hd
  let hp : Nat.Prime 5 := by decide
  let j : HeckeIndices 5 := ⟨some 0,Or.inr rfl⟩
  let g := Orbit.fixedShift 5 hp j
  have e : ∑ _i : HeckeIndices 5, π g vector = 0 := by
    calc
      _ = ∑ i : HeckeIndices 5, π (Orbit.fixedShift 5 hp i) vector := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun T => T vector) (same_shift_of_finite 5 hp j i)
      _ = 0 := by
        rw [quotient_hecke,show @rootCount 5 ⟨hp⟩ = 1 by decide,Nat.cast_one,
          sub_self,mul_zero,zero_smul]
  rw [Finset.sum_const,Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at e
  have hn : (Fintype.card (HeckeIndices 5) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨j⟩).ne'
  have hz := (smul_eq_zero.mp e).resolve_left hn
  have h := congrArg (π g⁻¹) hz
  rw [map_zero,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one] at h
  exact vector_ne_zero h

end
end Level23.Adelic.Automorphic
