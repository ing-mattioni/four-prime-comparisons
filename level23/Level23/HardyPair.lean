module
public import Level23.HardyPetersson
public import Level23.DimensionConjugation
public import Level23.ArtinCompletion

/-! The two weight-one types and the order-two quotient at the real place:
the archimedean parameter is trivial on the connected component, with
complex conjugation interchanging the two characters. -/
@[expose] public section
open UpperHalfPlane Topology Filter
open scoped MatrixGroups Manifold InnerProductSpace ComplexConjugate
namespace Level23.Adelic.Automorphic
open Form Arch
noncomputable section

def extremal : Artin.V →ₗ[ℂ] Hardy where
  toFun x := x 0 • Sz (false,I) + x 1 • Sz (true,I)
  map_add' x y := by simp [add_smul,add_add_add_comm]
  map_smul' c x := by simp [smul_add,smul_smul]

theorem extremal_swap (x : Artin.V) : infinityAction J (extremal x) = extremal (Artin.exchange x) := by
  have hJ (b : Bool) : infinityAction J (Sz (b,I)) = Sz (!b,I) :=
    petersson.action_Sz_J weak_holomorphic b I
  change infinityAction J (x 0 • Sz (false,I) + x 1 • Sz (true,I)) =
      Artin.exchange x 0 • Sz (false,I) + Artin.exchange x 1 • Sz (true,I)
  rw [map_add,map_smul,map_smul,hJ,hJ,Artin.exchange_apply,add_comm]
  rfl

theorem extremal_values (x : Artin.V) : extremal x (false,I) = x 0 ∧ extremal x (true,I) = x 1 := by
  have hd : 2 * Complex.I / (Complex.I - conj Complex.I) = 1 := by
    rw [Complex.conj_I,sub_neg_eq_add,← two_mul,div_self (by simp)]
  change (x 0 • Sz (false,I) + x 1 • Sz (true,I)) (false,I) = x 0 ∧
    (x 0 • Sz (false,I) + x 1 • Sz (true,I)) (true,I) = x 1
  simp only [← Sz_inner,inner_add_right,inner_smul_right]
  simp only [Sz_inner,Sz_apply,szego,coe_I,hd]
  simp

theorem extremal_injective : Function.Injective extremal := by
  intro x y he
  have h := extremal_values x
  rw [he,(extremal_values y).1,(extremal_values y).2] at h
  funext i
  fin_cases i
  · exact h.1.symm
  · exact h.2.symm

theorem extremal_weight (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
    infinityAction k (Sz (false,I)) = weight k • Sz (false,I) := by
  apply hardyEmbedding.injective
  rw [hardyEmbedding_intertwines,map_smul,hardyEmbedding_pure,pure_rot _ _ hp hk]

theorem reflected_weight (k : G ℝ) : weight (J*k*J) = conj (weight k) := by
  have e : J • I = I := by apply UpperHalfPlane.ext; simp [coe_J_smul]
  rw [weight,weight,map_mul,map_mul,det_J,neg_mul,one_mul,mul_neg_one,neg_neg,
      denom_cocycle_σ,denom_J_mul,e,sigma_J,denom_J,mul_one,map_div₀,Complex.conj_ofReal]
  rfl

theorem extremal_reflected (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
    infinityAction k (Sz (true,I)) = conj (weight k) • Sz (true,I) := by
  have he : J • I = I := by apply UpperHalfPlane.ext; simp [coe_J_smul]
  have hs : (J*k*J) • I = I := by rw [mul_smul,mul_smul,he,hk,he]
  have hJ : infinityAction J (Sz (false,I)) = Sz (true,I) :=
    petersson.action_Sz_J weak_holomorphic false I
  have he' : k * J = J * (J*k*J) := by rw [← mul_assoc,← mul_assoc,← sq,J_sq,one_mul]
  have hmul (a b : G ℝ) (v : Hardy) :
      infinityAction (a*b) v = infinityAction a (infinityAction b v) := by
    rw [map_mul]; rfl
  rw [← hJ,← hmul,he',hmul,extremal_weight _ (conjugate_positive _ hp) hs,
      reflected_weight,map_smul]

theorem archimedean_comparison (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    {c : Artin.Absolute} (hc : ∀ x, ι (c x) = conj (ι x)) :
    ∃ T : Artin.V →ₗ[ℂ] Hardy, Function.Injective T ∧
      LinearMap.range T = LinearMap.range extremal ∧
      (∀ x, infinityAction J (T x) = T (Artin.absoluteRho c x)) := by
  obtain ⟨U,hU⟩ := Artin.absolute_exchange_basis ι hc
  refine ⟨extremal.comp U.symm.toLinearMap,extremal_injective.comp U.symm.injective,?_,?_⟩
  · rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top]
  · intro x
    change infinityAction J (extremal (U.symm x)) = extremal (U.symm (Artin.absoluteRho c x))
    rw [extremal_swap,← U.symm_apply_apply (Artin.exchange _),← hU,U.apply_symm_apply]

end
end Level23.Adelic.Automorphic
