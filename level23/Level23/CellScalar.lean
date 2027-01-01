module
public import Level23.CellComparison

/-! Base change of the inverse local Euler factor for any representation
of a finite group. No choice of a basis for the fixed space is needed. -/
@[expose] public section
open Module Polynomial Representation
open scoped Classical TensorProduct
namespace Level23.Cell
noncomputable section
open LineB Artin.CubicFamily.Split.ArtinExtension

variable {G k V : Type} [Group G] [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (R : Representation k G V)
    (I : Subgroup G)

omit [CharZero k] in
theorem invariant_stable {g : G} (hg : g ∈ Subgroup.normalizer I) :
    ∀ x ∈ Local.inv R I, R g x ∈ Local.inv R I := by
  intro x hx t
  have ht := (Subgroup.mem_normalizer_iff''.mp hg t.val).mp t.property
  have he : R (g⁻¹ * t.val * g) x = x := hx ⟨_,ht⟩
  change R t.val (R g x) = R g x
  conv_rhs => rw [← he]
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul]
  congr 2
  group

variable [Fintype G] [FiniteDimensional k V]

def average : End k V :=
  (Fintype.card I : k)⁻¹ • ∑ t : I, R t.val

omit [FiniteDimensional k V] in
theorem proj : LinearMap.IsProj (Local.inv R I) (average R I) := by
  let _ : Invertible (Fintype.card I : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have he := Representation.isProj_averageMap (R.comp I.subtype)
  simpa only [averageMap,GroupAlgebra.average,invOf_eq_inv,map_smul,map_sum,
    asAlgebraHom_of,average,MonoidHom.comp_apply,Subgroup.coe_subtype,Local.inv] using he

theorem ambient (g : G) (hg : ∀ x ∈ Local.inv R I, R g x ∈ Local.inv R I) :
    (R g * average R I).charpoly.reverse = Local.factor R I g hg := by
  let a := (average R I).codRestrict (Local.inv R I) (proj R I).1
  have ha : a.comp (Local.inv R I).subtype = LinearMap.id := by
    exact LinearMap.ext fun x => Subtype.ext ((proj R I).2 _ x.property)
  exact Local.on_fixed R I a (Local.inv R I).subtype ha (R g) g hg rfl

variable (K : Type) [Field K] [CharZero K] [Algebra k K]

omit [CharZero k] [CharZero K] in
theorem reverse_change (T : End k V) :
    (T.baseChange K).charpoly.reverse = T.charpoly.reverse.map (algebraMap k K) := by
  let b := Module.finBasis k V
  rw [← LinearMap.charpoly_toMatrix (T.baseChange K) (b.baseChange K),
    ← LinearMap.charpoly_toMatrix T b,Matrix.reverse_charpoly,Matrix.reverse_charpoly,
    ← Local.charpoly_change]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply,← Algebra.algebraMap_eq_smul_one]

theorem base_factor (g : G)
    (hg : ∀ x ∈ Local.inv R I, R g x ∈ Local.inv R I)
    (hK : ∀ x ∈ Local.inv (extend K R) I, extend K R g x ∈ Local.inv (extend K R) I) :
    Local.factor (extend K R) I g hK = (Local.factor R I g hg).map (algebraMap k K) := by
  rw [← ambient,← ambient,← reverse_change K]
  change _ = (Module.End.baseChangeHom k K V (R g * average R I)).charpoly.reverse
  rw [map_mul]
  have he : Module.End.baseChangeHom k K V (average R I) = average (extend K R) I := by
    simp only [average,map_smul,map_sum]
    rw [← algebraMap_smul K (Fintype.card I : k)⁻¹,map_inv₀,map_natCast]
    rfl
  rw [he]
  rfl

end
end Level23.Cell
