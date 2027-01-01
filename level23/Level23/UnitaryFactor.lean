module
public import Level23.UnitaryProject

/-! Factorization of the normalized global matrix coefficient. -/
@[expose] public section
namespace Level23.Adelic.Automorphic.Form
noncomputable section
variable (B : Form)

def unitCoeff (g : G A) : ℂ :=
  inner ℂ B.vector (B.π g B.vector) / inner ℂ B.vector B.vector

theorem self_ne_zero : inner ℂ B.vector B.vector ≠ 0 :=
  fun h => B.vector_ne_zero (inner_self_eq_zero.mp h)

theorem unitCoeff_one : B.unitCoeff 1 = 1 := by
  rw [unitCoeff,map_one]
  exact div_self B.self_ne_zero

theorem unitCoeff_factor (S : Subgroup (G A)) (h : B.SimpleType) (hs : LocalSupport S)
    (g : G A) (hg : g ∈ S) (x : G A) (hx : ∀ s ∈ S, Commute s x) :
    B.unitCoeff (g*x) = B.unitCoeff g * B.unitCoeff x := by
  let W := B.localSpace S
  let _ : CompleteSpace W := (B.local_closed S).completeSpace_coe
  have hw : B.Stable S W := B.local_stable S
  obtain ⟨c,hc⟩ := B.scalar_projection S h hs W hw le_rfl x hx
  have hv : W.starProjection B.vector = B.vector :=
    W.starProjection_mem_subspace_eq_self ⟨_,B.local_vector S⟩
  have he (u) : inner ℂ B.vector u = inner ℂ B.vector (W.starProjection u) := by
    rw [← W.inner_starProjection_left_eq_right,hv]
  have H : B.unitCoeff x = c := by
    rw [unitCoeff,he (B.π x B.vector),hc,inner_smul_right,
      mul_div_cancel_right₀ _ (B.self_ne_zero)]
  rw [H,unitCoeff,unitCoeff,mul_act,he (B.π g _),B.local_projection S W hw g hg,
    hc,map_smul,inner_smul_right]
  ring

end
end Level23.Adelic.Automorphic.Form
