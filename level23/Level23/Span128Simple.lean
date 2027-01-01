module
public import Level23.Span128Coefficient
public import Level23.Span128Weights

/-! Classification of simple regular representations of Γ × Gₘ.
No assumption of algebraic closure, finite-dimensionality or semisimplicity.
A single nonzero matrix coefficient on the central torus suffices. -/

@[expose] public section
open scoped Classical
namespace Level23.LineB.Density
noncomputable section
open Representation Tate

variable {Γ k V : Type*} [Group Γ] [Field k] [AddCommGroup V] [Module k V]
    {R : Representation k (Γ × kˣ) V}

def delta (R : Representation k (Γ × kˣ) V) (t : kˣ) (j : ℤ) :
    IntertwiningMap R R :=
  (R (1,t) - t.val^j • LinearMap.id).intertwiningMap_of_isIntertwiningMap R R (by
    intro g v
    have hc : (1,t) * g = g * (1,t) := Prod.ext (one_mul _ |>.trans (mul_one _).symm)
      (mul_comm t g.2)
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,
      ← Module.End.mul_apply,← map_mul,hc]
    rfl)

theorem torus_scalar [Infinite k] [Nontrivial V] (hr : Regular coordinates R)
    (hs : R.IsIrreducible) : ∃ j : ℤ, ∀ (t : kˣ) v, R (1,t) v = t.val^j • v := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero k hv
  obtain ⟨P,hP⟩ := hr v φ
  obtain ⟨n,p,hp⟩ := clear 1 P
  have hn : ∃ d, p.coeff d ≠ 0 := by
    by_contra! h
    have hz : p = 0 := Polynomial.ext fun d => by rw [h,Polynomial.coeff_zero]
    have he := hp 1
    rw [hz,Polynomial.eval_zero,hP,Units.val_one,one_pow,one_mul] at he
    change 0 = φ (R 1 v) at he
    rw [map_one,Module.End.one_apply] at he
    exact hφ he.symm
  obtain ⟨d,hd⟩ := hn
  let j : ℤ := (d : ℤ) - (n : ℤ)
  refine ⟨j,fun t w => ?_⟩
  have no : ¬ Function.Surjective (delta R t j) := by
    intro surj
    obtain ⟨z,hz⟩ := surj v
    change R (1,t) z - t.val^j • z = v at hz
    obtain ⟨Q,hQ⟩ := hr z φ
    obtain ⟨m,f,hf⟩ := clear 1 Q
    apply hd
    apply difference t (n := n) (m := m) d (fun u => φ (R (1,u) z)) p f
    · intro u
      rw [hp,hP,← hz,map_sub,map_smul,map_sub,map_smul,smul_eq_mul,
        ← Module.End.mul_apply,← map_mul]
      rw [show (1,u) * ((1,t) : Γ × kˣ) = (1,t*u) by
        exact Prod.ext (one_mul _) (mul_comm _ _)]
    · intro u
      rw [hf,hQ]
  have ez := (IsIrreducible.surjective_or_eq_zero (delta R t j)).resolve_left no
  apply sub_eq_zero.mp
  change delta R t j w = 0
  rw [ez]; rfl

theorem classify [CharZero k] [Nontrivial V] (hr : Regular coordinates R)
    (hs : R.IsIrreducible) :
    ∃! j : ℤ, ∃ ρ : Representation k Γ V, ρ.IsIrreducible ∧ R = weight ρ j := by
  obtain ⟨j,hj⟩ := torus_scalar hr hs
  let ρ : Representation k Γ V := R.comp (MonoidHom.inl Γ kˣ)
  have he : R = weight ρ j := by
    apply MonoidHom.ext
    rintro ⟨g,t⟩
    apply LinearMap.ext
    intro v
    rw [weight_apply]
    change R (g,t) v = t.val^j • R (g,1) v
    rw [← hj,← Module.End.mul_apply,← map_mul]
    simp
  have hρ : ρ.IsIrreducible := by
    rw [he] at hs
    exact (twist_irreducible_iff ρ _ _ (fun g => ⟨(g,1),rfl⟩)).mp hs
  refine ⟨j,⟨ρ,hρ,he⟩,?_⟩
  rintro r ⟨σ,_,e⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let t : kˣ := Units.mk0 2 (by norm_num)
  have hz := hj t v
  rw [e,weight_apply,map_one,Module.End.one_apply] at hz
  have hq : (2 : ℚ)^r = 2^j := by
    apply (algebraMap ℚ k).injective
    rw [map_zpow₀,map_zpow₀,map_ofNat]
    exact smul_left_injective k hv hz
  exact (zpow_right_strictMono₀ (show (1:ℚ) < 2 by norm_num)).injective hq

end
end Level23.LineB.Density
