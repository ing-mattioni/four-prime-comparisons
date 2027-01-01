module
public import Level23.UniFactor
public import Level23.UniHilbCusp

/-! Simplicity of the joint type, irreducibility on the Petersson
completion and irreducibility of its image in cuspidal L². -/
@[expose] public section
open scoped Classical ComplexConjugate
namespace Level23.Adelic.Uniform
noncomputable section

namespace Form
variable {D : Datum} (B : Form D)

theorem joint_line (hh : B.ArchHolomorphic) (x : B.H)
    (hx : ∀ v, B.LocalLine v x) (hw : B.WeightLine x) :
    ∃ c : ℂ, x = c • B.pure := by
  let c := conj (inner ℂ x B.pure)
  let y := x - c • B.pure
  have h0 : inner ℂ y B.pure = 0 := by
    rw [show y = x - c • B.pure from rfl,inner_sub_left,inner_smul_left,
      inner_self_eq_norm_sq_to_K,B.norm_pure]
    simp [c]
  have hl (v) : B.LocalLine v y :=
    B.local_sub v (hx v) (B.local_smul v (B.local_pure v) c)
  have hy : B.WeightLine y := by
    intro k hp hk
    unfold y
    rw [map_sub,map_smul,hw _ hp hk,B.pure_rot _ hp hk,smul_sub,smul_comm c]
  have ho (g : G A) : (innerSL ℂ y) (B.π g B.vector) = 0 := by
    change inner ℂ y (B.π g B.vector) = 0
    rw [← B.recover_vector,map_smul,inner_smul_right,B.global_mixed hh hl hy,h0,zero_mul,mul_zero]
  exact ⟨c,sub_eq_zero.mp (inner_self_eq_zero.mp (B.total (innerSL ℂ y) ho y))⟩

theorem scalar_on_generator (hh : B.ArchHolomorphic) (T : B.H →L[ℂ] B.H)
    (ht : B.Commutes T) : ∃ c : ℂ, T B.vector = c • B.vector := by
  have hl (v) : B.LocalLine v (T B.pure) :=
    B.local_map v (B.local_pure v) T.toLinearMap (fun k => ht (embedP v k))
  have hw : B.WeightLine (T B.pure) := by
    intro k hp hk
    change B.π (Automorphic.Form.realInc k) (T B.pure) = _
    rw [← ht]
    change T (B.archRep k B.pure) = _
    rw [B.pure_rot k hp hk,map_smul]
  obtain ⟨c,hc⟩ := B.joint_line hh _ hl hw
  refine ⟨c,?_⟩
  rw [← B.recover_vector,map_smul,hc,smul_comm]

theorem simple (hh : B.ArchHolomorphic) : B.Irreducible :=
  B.irreducible_of_commutant (B.scalar_on_generator hh)
end Form

variable (D : Datum)

theorem irreducible : (petersson D).Irreducible :=
  (petersson D).simple (weak_holomorphic D)

theorem cusp_simple (W : Submodule ℂ (cuspL2 D)) (hw : W ≤ cuspImage D)
    (hc : IsClosed (W : Set (cuspL2 D))) (hi : ∀ g, ∀ v ∈ W, cuspAction D g v ∈ W) :
    W = ⊥ ∨ W = cuspImage D := cuspImage_irreducible D (irreducible D) W hw hc hi

end
end Level23.Adelic.Uniform
