module
public import Level23.AdelicStrong
public import Level23.Whittaker
public import Level23.AllPrimes

/-!
# Weighted finite translates of the adelization

The formula uses any positive level representative. In its finite frame k
the translating matrices are k⁻¹ r⁻¹ k with r the usual Hecke matrices.
It applies also at 23 where the extra summand vanishes.
-/
@[expose] public section
open NumberField UpperHalfPlane OMA.P_mo_398280_R1_H4 OMA.Mo131814
open scoped MatrixGroups
namespace Level23.Adelic
noncomputable section

def weight (g : G ℝ) : ℂ := (Real.sqrt g.det.val : ℂ) / denom g I

theorem real_weight (g : G ℝ) : realValue g = weight g * fFun (g • I) := by
  rw [realValue,weight]; ring

variable (p : ℕ) (hp : p.Prime)

theorem weighted (g : G ℝ) (hg : 0 < g.det.val) (i : Option (Fin p)) :
    realValue (heckeR p hp i * g) =
      (Real.sqrt p : ℂ) * weight g *
        (fFun (heckeR p hp i • (g • I)) / denom (heckeR p hp i) ↑(g • I)) := by
  rw [realValue, weight, map_mul, Units.val_mul, heckeR_det, mul_smul,
    Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, denom_cocycle_σ, σ, ite_eq_left hg,
    ContinuousAlgEquiv.refl_apply]
  ring

theorem weighted_none (g : G ℝ) (hg : 0 < g.det.val) :
    realValue (heckeR p hp none * g) =
      (Real.sqrt p : ℂ) * weight g * fFun (ofComplex ((p : ℂ) * ↑(g • I))) := by
  rw [weighted p hp g hg, ← heckeR_smul_none p hp (g • I), ofComplex_apply]
  simp [denom, heckeR_matrix, heckeRep]

theorem weighted_some (g : G ℝ) (hg : 0 < g.det.val) (j : Fin p) :
    realValue (heckeR p hp (some j) * g) =
      (Real.sqrt p : ℂ) * weight g *
        (fFun (ofComplex (((↑(g • I) : ℂ) + j.val) / p)) / p) := by
  rw [weighted p hp g hg, ← heckeR_smul_some p hp j (g • I), ofComplex_apply]
  simp [denom, heckeR_matrix, heckeRep]

theorem real_eigen (g : G ℝ) (hg : 0 < g.det.val) :
    Classical.character p * realValue (heckeR p hp none * g) +
    ∑ j : Fin p, realValue (heckeR p hp (some j) * g) =
      (Real.sqrt p : ℂ) * (e p : ℂ) * realValue g := by
  rw [weighted_none p hp g hg]
  simp_rw [weighted_some p hp g hg]
  rw [← Finset.mul_sum, ← Finset.sum_div]
  have h := congrFun (Classical.eigen p hp) (g • I)
  rw [Classical.hecke, ← Fin.sum_univ_eq_sum_range, Pi.smul_apply, smul_eq_mul] at h
  rw [real_weight]
  linear_combination (Real.sqrt p : ℂ) * weight g * h

def shift (k : G F) (i : Option (Fin p)) : G A :=
  join 1 (k⁻¹ * (qFinite (heckeQ p hp i))⁻¹ * k)

theorem translated {x : G A} {q : G ℚ} (hq : Good x q) (i : Option (Fin p)) :
    lift (x * shift p hp (qFinite q * finitePart x) i) =
      realValue (heckeR p hp i * (qReal q * arch x)) := by
  let r := heckeQ p hp i
  have hr : qReal r = heckeR p hp i := rfl
  have pos : 0 < (qReal r * (qReal q * arch x)).det.val := by
    rw [hr, map_mul, Units.val_mul]
    exact mul_pos (heckeR_pos p hp i) hq.2
  have he : Good (x * shift p hp (qFinite q * finitePart x) i) (r * q) := by
    constructor
    · rw [map_mul, shift, map_mul, finite_join]
      change qFinite r * qFinite q * (_ * ((_ * (qFinite r)⁻¹) * _)) ∈ K1
      convert hq.1 using 1
      group
    · rw [map_mul qReal, shift, map_mul arch, arch_join, mul_one, mul_assoc]
      exact pos
  rw [lift_eq he, map_mul, hr, shift, map_mul arch, arch_join, mul_one, mul_assoc]

def finiteSum (k : G F) (φ : G A → ℂ) (x : G A) : ℂ :=
  Classical.character p * φ (x * shift p hp k none) +
    ∑ j : Fin p, φ (x * shift p hp k (some j))

theorem lift_eigen {x : G A} {q : G ℚ} (hq : Good x q) :
    finiteSum p hp (qFinite q * finitePart x) lift x =
      (Real.sqrt p : ℂ) * (e p : ℂ) * lift x := by
  unfold finiteSum
  simp_rw [translated p hp hq]
  rw [lift_eq hq]
  exact real_eigen p hp _ hq.2

theorem all_translates (x : G A) :
    ∃ k ∈ K1, ∀ (p : ℕ) (hp : p.Prime),
      finiteSum p hp k lift x =
        (Real.sqrt p : ℂ) * ((@rootCount p ⟨hp⟩ : ℂ) - 1) * lift x := by
  obtain ⟨q,hq⟩ := decomposition x
  refine ⟨_,hq.1,fun p hp => ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  rw [lift_eigen p hp hq, all_primes]
  push_cast
  rfl

end
end Level23.Adelic
