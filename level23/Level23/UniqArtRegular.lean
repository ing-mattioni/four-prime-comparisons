module
public import Level23.UniqArtScalar

/-! No chosen realization as a subspace, or even a finite dimension,
is needed. Triviality on the kernel of restriction suffices. -/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily.Split.ArtinExtension
noncomputable section
open ArtinMotive Representation

variable {m : Parameter} {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (ρ : Representation k Absolute V)

theorem quotient_action (h : (Geom.restrict m).ker ≤ ρ.ker) :
    ∃! R : Representation k Gal(L m/ℚ) V, ρ = R.comp (Geom.restrict m) := by
  let f := Geom.restrict m
  let s := Function.surjInv (Geom.restrict_surjective m)
  have he (g : Absolute) : ρ (s (f g)) = ρ g :=
    ρ.eq_iff.mpr (h (f.eq_iff.mp (Function.surjInv_eq (Geom.restrict_surjective m) _)))
  let R : Representation k Gal(L m/ℚ) V :=
    { toFun := fun g => ρ (s g)
      map_one' := by rw [← map_one f,he,map_one]
      map_mul' := by
        intro x y
        obtain ⟨g,rfl⟩ := Geom.restrict_surjective m x
        obtain ⟨g',rfl⟩ := Geom.restrict_surjective m y
        change ρ (s (f g * f g')) = ρ (s (f g)) * ρ (s (f g'))
        rw [← map_mul,he,he,he,map_mul] }
  refine ⟨R,MonoidHom.ext (fun g => (he g).symm),?_⟩
  intro T hT
  apply MonoidHom.ext
  intro x
  obtain ⟨g,rfl⟩ := Geom.restrict_surjective m x
  exact (DFunLike.congr_fun hT g).symm.trans (he g).symm

def index (m : Parameter) : Gal(L m/ℚ) ≃ Ω m := (perm m).trans (point m)

theorem index_action (g : Absolute) (x : Ω m) :
    (index m).symm (gal m g x) = Geom.restrict m g * (index m).symm x := by
  obtain ⟨a,rfl⟩ := (index m).surjective x
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_eq]
  exact (point_action m g (perm m a)).trans
    (congrArg (point m) (map_mul (action m) (Geom.restrict m g) a).symm)

def matrixCoefficient (R : Representation k Gal(L m/ℚ) V) (l : Module.Dual k V) :
    IntertwiningMap (R.comp (Geom.restrict m)) (H m k) where
  toLinearMap :=
    { toFun := fun v x => l (R ((index m).symm x)⁻¹ v)
      map_add' := by intro x y; funext a; simp
      map_smul' := by intro c x; funext a; simp }
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    funext x
    change l (R ((index m).symm x)⁻¹ (R (Geom.restrict m g) v)) =
      l (R ((index m).symm (gal m g⁻¹ x))⁻¹ v)
    rw [index_action,map_inv (Geom.restrict m),mul_inv_rev,inv_inv,map_mul]
    rfl

theorem in_regular (h : (Geom.restrict m).ker ≤ ρ.ker) (hs : ρ.IsIrreducible) :
    ∃ U : Sub m k, Nonempty (ρ.Equiv U.toRepresentation) := by
  obtain ⟨R,rfl,_⟩ := quotient_action ρ h
  have hn : (⊤ : Submodule k V) ≠ ⊥ := fun he =>
    (top_ne_bot : (⊤ : Subrepresentation (R.comp (Geom.restrict m))) ≠ ⊥)
      (Subrepresentation.toSubmodule_injective he)
  obtain ⟨v,_,hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero k hv
  let T := matrixCoefficient R l
  have ht : T ≠ 0 := by
    intro hz
    have e : T v (index m 1) = 0 := by rw [hz]; rfl
    change l (R ((index m).symm (index m 1))⁻¹ v) = 0 at e
    rw [Equiv.symm_apply_apply,inv_one,map_one] at e
    exact hl e
  exact ⟨T.range,⟨rangeEquiv T ((IsIrreducible.injective_or_eq_zero T).resolve_right ht)⟩⟩

end
end Level23.Artin.CubicFamily.Split.ArtinExtension
