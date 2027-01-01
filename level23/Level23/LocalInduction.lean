module
public import Level23.MonomialBasis
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Local Artin determinants by averaging over inertia
All ranks, all finite inertia images, with no tameness condition. The group may be infinite.
The determinant and trace on fixed vectors reduce to computations on the full induced module.
-/
@[expose] public section
open Representation
namespace Level23.LocalInduction
noncomputable section
variable {G k V W : Type*} [Group G] [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem det_swap [FiniteDimensional k V] [FiniteDimensional k W]
    (u : V →ₗ[k] W) (v : W →ₗ[k] V) (x : k) :
    LinearMap.det (1 - x • (v ∘ₗ u)) = LinearMap.det (1 - x • (u ∘ₗ v)) := by
  classical
  let b := Module.finBasis k V
  let c := Module.finBasis k W
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix c,
    map_sub, map_sub, map_smul, map_smul, LinearMap.toMatrix_one, LinearMap.toMatrix_one,
    LinearMap.toMatrix_comp b c b, LinearMap.toMatrix_comp c b c,
    ← Matrix.smul_mul, Matrix.det_one_sub_mul_comm, Matrix.mul_smul]

variable (ρ : Representation k G V) (I : Subgroup G)

abbrev fixed := Representation.invariants (ρ.comp I.subtype)

def frobenius (g : G) (hg : g ∈ Subgroup.normalizer I) : Module.End k (fixed ρ I) :=
  (ρ g).restrict (p := fixed ρ I) (q := fixed ρ I) (by
    intro v hv i
    let j : I := ⟨g⁻¹ * i.val * g, (Subgroup.mem_normalizer_iff''.mp hg _).mp i.property⟩
    change ρ i.val (ρ g v) = ρ g v
    have hj : ρ j.val v = v := hv j
    rw [← Module.End.mul_apply, ← map_mul, show i.val * g = g * j.val by
      simp [j, ← mul_assoc], map_mul, Module.End.mul_apply, hj])

theorem lift_independent (g : G) (hg : g ∈ Subgroup.normalizer I) (i : I)
    (hi : g * i.val ∈ Subgroup.normalizer I) :
    frobenius ρ I (g * i.val) hi = frobenius ρ I g hg := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change ρ (g * i.val) v.val = ρ g v.val
  rw [map_mul, Module.End.mul_apply, show ρ i.val v.val = v.val from v.property i]

variable [Fintype I] [CharZero k]

def avg : Module.End k V :=
  (Fintype.card I : k)⁻¹ • ∑ i : I, ρ i.val

omit [CharZero k] in
theorem avg_fixed (v : V) : avg ρ I v ∈ fixed ρ I := by
  intro j
  change ρ j.val (avg ρ I v) = _
  simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    ← Module.End.mul_apply, ← map_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft j) _ _ (by intro i; rfl)

theorem avg_id (v : fixed ρ I) : avg ρ I v.val = v.val := by
  have he (i : I) : ρ i.val v.val = v.val := v.property i
  simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply, he, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  rw [inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]

def project : V →ₗ[k] fixed ρ I := (avg ρ I).codRestrict _ (avg_fixed ρ I)

theorem factor (g : G) (hg : g ∈ Subgroup.normalizer I) :
    frobenius ρ I g hg = project ρ I ∘ₗ (ρ g ∘ₗ (fixed ρ I).subtype) := by
  apply LinearMap.ext
  intro v
  exact Subtype.ext (avg_id ρ I (frobenius ρ I g hg v)).symm

omit [CharZero k] in
theorem ambient (g : G) :
    (ρ g ∘ₗ (fixed ρ I).subtype) ∘ₗ project ρ I =
      (Fintype.card I : k)⁻¹ • ∑ i : I, ρ (g * i.val) := by
  change ρ g * avg ρ I = _
  simp only [avg, mul_smul_comm, Finset.mul_sum, map_mul]

variable [FiniteDimensional k V]
theorem det_restrict (g : G) (h : ∀ v ∈ fixed ρ I, ρ g v ∈ fixed ρ I) (x : k) :
    LinearMap.det (1 - x • (ρ g).restrict h) =
      LinearMap.det (1 - x • ((Fintype.card I : k)⁻¹ • ∑ i : I, ρ (g * i.val))) := by
  have he : (ρ g).restrict h = project ρ I ∘ₗ (ρ g ∘ₗ (fixed ρ I).subtype) := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (avg_id ρ I ((ρ g).restrict h v)).symm
  rw [he, det_swap, ambient]

theorem det_formula (g : G) (hg : g ∈ Subgroup.normalizer I) (x : k) :
    LinearMap.det (1 - x • frobenius ρ I g hg) =
      LinearMap.det (1 - x • ((Fintype.card I : k)⁻¹ • ∑ i : I, ρ (g * i.val))) := by
  rw [factor, det_swap, ambient]

theorem trace_formula (g : G) (hg : g ∈ Subgroup.normalizer I) :
    LinearMap.trace k _ (frobenius ρ I g hg) =
    (Fintype.card I : k)⁻¹ * ∑ i : I, LinearMap.trace k V (ρ (g * i.val)) := by
  rw [factor, LinearMap.trace_comp_comm', ambient, map_smul, map_sum, smul_eq_mul]

end
end Level23.LocalInduction
