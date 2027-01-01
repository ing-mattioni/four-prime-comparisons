module
public import Level23.SplBridgeRestricted

/-! Transporting fixed subspaces through conjugate subgroups. -/
@[expose] public section
open Module Representation
namespace Level23.LineB.Local
noncomputable section

variable {G k W : Type*} [Group G] [Field k]
  [AddCommGroup W] [Module k W]
  (ρ : Representation k G W) (I : Subgroup G) (a : G)

theorem exchange (x : W) (b : G) : ρ (MulAut.conj a b) (ρ a x) = ρ a (ρ b x) := by
  rw [← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,MulAut.conj_apply,inv_mul_cancel_right]

theorem inv_forward (x : inv ρ I) :
    ρ a x.val ∈ inv ρ (I.map (MulAut.conj a)) := by
  intro t
  obtain ⟨b,hb,h⟩ := Subgroup.mem_map.mp t.property
  change ρ t.val (ρ a x.val) = ρ a x.val
  rw [← h]
  exact (exchange ρ a x.val b).trans (congrArg (ρ a) (x.property ⟨b,hb⟩))

theorem inv_backward (x : inv ρ (I.map (MulAut.conj a))) :
    ρ a⁻¹ x.val ∈ inv ρ I := by
  intro t
  have hx : ρ (MulAut.conj a t.val) x.val = x.val :=
    x.property ⟨_,Subgroup.mem_map_of_mem _ t.property⟩
  change ρ t.val (ρ a⁻¹ x.val) = ρ a⁻¹ x.val
  conv_rhs => rw [← hx]
  rw [← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,MulAut.conj_apply]
  congr 2
  group

def invConj : inv ρ I ≃ₗ[k] inv ρ (I.map (MulAut.conj a)) where
  toFun x := ⟨_,inv_forward ρ I a x⟩
  invFun x := ⟨_,inv_backward ρ I a x⟩
  left_inv x := by
    apply Subtype.ext
    change ρ a⁻¹ (ρ a x.val) = x.val
    rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl
  right_inv x := by
    apply Subtype.ext
    change ρ a (ρ a⁻¹ x.val) = x.val
    rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  map_add' x y := Subtype.ext ((ρ a).map_add _ _)
  map_smul' c x := Subtype.ext ((ρ a).map_smul _ _)

variable [FiniteDimensional k W]

theorem factor_conj (b : G) (hb : ∀ x ∈ inv ρ I, ρ b x ∈ inv ρ I)
    (h : ∀ x ∈ inv ρ (I.map (MulAut.conj a)),
      ρ (MulAut.conj a b) x ∈ inv ρ (I.map (MulAut.conj a))) :
    factor ρ (I.map (MulAut.conj a)) (MulAut.conj a b) h = factor ρ I b hb := by
  let e := invConj ρ I a
  have he : e.conj ((ρ b).restrict hb) = (ρ (MulAut.conj a b)).restrict h := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    exact Subtype.ext (exchange ρ a y.val b).symm
  rw [factor,factor,← he,LinearEquiv.charpoly_conj]

end
end Level23.LineB.Local
