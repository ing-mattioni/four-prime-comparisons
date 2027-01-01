module
public import Level23.FamDistinctLinear

/-! Separating a primitive character from the span of *all* smaller
conductors, using independence of the characters on Z/NZ. -/
@[expose] public section
open UpperHalfPlane CongruenceSubgroup DirichletCharacter
open scoped MatrixGroups ModularForm Classical
namespace Level23.Artin.CubicFamily
noncomputable section

variable {N : ℕ} [NeZero N]
def Transforms (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) : Prop :=
  ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * (γ 1 0 * (z : ℂ) + γ 1 1) * f z

private def orbit (N : ℕ) [NeZero N] (z : ℍ) : (ℍ → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun f x := if hx : IsUnit x then
    let γ := (gamma0_lift_unit x hx).choose
    f (γ • z) / (γ 1 0 * (z : ℂ) + γ 1 1) else 0
  map_add' f g := by
    funext x
    by_cases h : IsUnit x <;> simp [h,add_div]
  map_smul' c f := by
    funext x
    by_cases h : IsUnit x <;> simp [h,mul_div_assoc]

private theorem orbit_eq {χ : DirichletCharacter ℂ N} {f : ℍ → ℂ}
    (h : Transforms χ f) (z : ℍ) : orbit N z f = f z • ⇑χ := by
  funext x
  by_cases hx : IsUnit x
  · let γ := (gamma0_lift_unit x hx).choose
    obtain ⟨hg,he⟩ := (gamma0_lift_unit x hx).choose_spec
    have hn : (γ 1 0 * (z : ℂ) + γ 1 1) ≠ 0 := by
      simpa [UpperHalfPlane.denom] using
        (denom_ne_zero (γ : GL (Fin 2) ℝ) z)
    simp only [orbit,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left hx,Pi.smul_apply,smul_eq_mul]
    rw [h _ hg,he,div_eq_iff hn]
    ring
  · simp [orbit,hx,MulChar.map_nonunit _ hx]

theorem primitive_excludes_span {S : Set (ℍ → ℂ)} {χ : DirichletCharacter ℂ N} {f : ℍ → ℂ}
    (hp : χ.IsPrimitive) (h : Transforms χ f) (hf : f ≠ 0)
    (hs : ∀ g ∈ S, ∃ ψ : DirichletCharacter ℂ N, ¬ ψ.IsPrimitive ∧ Transforms ψ g) :
    f ∉ Submodule.span ℂ S := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hf
  change f z ≠ 0 at hz
  let T := {ψ : DirichletCharacter ℂ N | ¬ ψ.IsPrimitive}
  let U := Submodule.span ℂ ((fun ψ : DirichletCharacter ℂ N => ⇑ψ) '' T)
  have hsub : Submodule.span ℂ S ≤ U.comap (orbit N z) := by
    apply Submodule.span_le.mpr
    intro g hg
    obtain ⟨ψ,hψ,hg⟩ := hs g hg
    rw [SetLike.mem_coe,Submodule.mem_comap,orbit_eq hg]
    exact U.smul_mem _ (Submodule.subset_span ⟨ψ,hψ,rfl⟩)
  have hlin : LinearIndependent ℂ (fun ψ : DirichletCharacter ℂ N => ⇑ψ) := by
    have hi : Function.Injective (fun ψ : DirichletCharacter ℂ N => ψ.toMonoidHom) :=
      fun _ _ he => DFunLike.ext _ _ fun x => DFunLike.congr_fun he x
    exact (linearIndependent_monoidHom (ZMod N) ℂ).comp _ hi
  intro hi
  have hc : orbit N z f ∈ U := hsub hi
  rw [orbit_eq h] at hc
  apply hlin.notMem_span_image (s := T) (show χ ∉ T from fun hn => hn hp)
  simpa only [inv_smul_smul₀ hz] using U.smul_mem (f z)⁻¹ hc

end
end Level23.Artin.CubicFamily
