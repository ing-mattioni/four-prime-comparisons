module
public import Level23.CellScalar
public import Level23.CellArtTwist
public import Level23.CellTwistSimple
public import Level23.GeoChoice

/-! Local-to-global matching on the actual absolute representation.
The polynomial on inertia invariants is computed over the ℓ-adic field
before mapping its coefficients to the complex numbers. -/
@[expose] public section
open NumberField Polynomial
open scoped Classical TensorProduct
namespace Level23.Cell
noncomputable section
open Artin Artin.CubicFamily Artin.CubicFamily.Split ArtinExtension Reciprocity LineB LineB.Tate

local notation "Qbar" => AlgebraicClosure ℚ
variable {m : Parameter} {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    {M : Factors} {π : Partner m} {d : Kind}
    (ρ : Representation k Absolute V)

def cyclotomic (ℓ j : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k) : Representation k Absolute V :=
  twist ρ (MonoidHom.id Absolute) (power ℓ j i)

omit [CharZero k] in
theorem cyclotomic_simple (ℓ j : ℕ) [Fact ℓ.Prime] (i : ℤ_[ℓ] →+* k) :
    (cyclotomic ρ ℓ j i).IsIrreducible ↔ ρ.IsIrreducible :=
  twist_irreducible_iff _ _ _ Function.surjective_id

def LocalMatch [FiniteDimensional k V] (σ : k →+* ℂ) (ℓ : ℕ) (D : Factors) : Prop :=
  ∀ (p : Nat.Primes), p.val ≠ ℓ →
    ∀ Q : Ideal (𝓞 Qbar), ∀ [Q.IsPrime] [Q.LiesOver (Ideal.span {(p.val : ℤ)})],
    (∃ g : Absolute, IsArithFrobAt ℤ g Q) ∧
    ∀ g : Absolute, IsArithFrobAt ℤ g Q →
      ∃ ht : ∀ x ∈ Local.inv ρ (Q.inertia Absolute), ρ g x ∈ Local.inv ρ (Q.inertia Absolute),
        (Local.factor ρ (Q.inertia Absolute) g ht).map σ = D.poly p

local instance (m : Parameter) : Algebra (L m) Qbar := (Geom.embed m).toAlgebra

theorem absolute_match (a : Corresponds ρ d M π) (ℓ j : ℕ) [Fact ℓ.Prime]
    (i : ℤ_[ℓ] →+* k) (σ : k →+* ℂ) :
    letI := a.finite
    LocalMatch (cyclotomic ρ ℓ j i) σ ℓ (tate M j) := by
  have := a.finite
  let _ := σ.toAlgebra
  obtain ⟨R,⟨hr,ha⟩,_⟩ := a.arithmetic
  subst ρ
  change LocalMatch (realization ℓ j i (L m) R) σ ℓ (tate M j)
  intro p hne Q hQ hp
  have : Fact p.val.Prime := ⟨p.property⟩
  refine ⟨frob_exists Q p.val,?_⟩
  intro g hg
  have := maximal_under (L m) Q p.val
  have : (Q.under (𝓞 (L m))).LiesOver (Ideal.span {(p.val : ℤ)}) := Ideal.LiesOver.tower_bot Q _ _
  have hx := descend_frob (L m) Q hg
  obtain ⟨hb,he⟩ := (ha σ).finite p _ _ hx
  have hf := invariant_stable R _ (Local.frobenius_normalizes _ hx)
  obtain ⟨ht,hh⟩ := absolute_factor ℓ j i (L m) R Q hne hg hf
  refine ⟨ht,?_⟩
  have hbase : (Local.factor R _ _ hf).map σ = M.poly p :=
    (base_factor R _ ℂ _ hf hb).symm.trans he
  rw [hh,Polynomial.map_comp,hbase,Polynomial.map_mul,Polynomial.map_C,
    map_pow,map_natCast,Polynomial.map_X]
  rfl

theorem extend_corresponds (a : Corresponds ρ d M π) (K : Type) [Field K] [CharZero K]
    (j : k →+* K) :
    letI := j.toAlgebra
    Corresponds (extend K ρ) d M π := by
  let _ := j.toAlgebra
  obtain ⟨e⟩ := a.model
  obtain ⟨f⟩ := scalar_model ρ e j
  have := a.finite
  obtain ⟨R,⟨hr,_⟩,_⟩ := a.arithmetic
  apply of_model (extend K ρ) _ f a.comparison
  intro g hg
  have hh : ρ g = 1 := by rw [hr,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hg,map_one]
  rw [MonoidHom.mem_ker,extend,MonoidHom.comp_apply,hh,map_one]

def AdicSystem (M : Factors) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (k →+* PadicAlgCl ℓ) ∧
    Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧
    ∀ (v : k →+* PadicAlgCl ℓ), letI := v.toAlgebra
      ∀ j : ℕ, (cyclotomic (extend (PadicAlgCl ℓ) ρ) ℓ j (padicMap ℓ)).IsIrreducible ∧
        ∃ _ : FiniteDimensional (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[k] V),
        ∀ σ : PadicAlgCl ℓ ≃+* ℂ, LocalMatch
          (cyclotomic (extend (PadicAlgCl ℓ) ρ) ℓ j (padicMap ℓ)) σ.toRingHom ℓ (tate M j)

theorem adic_system [Algebra.IsAlgebraic ℚ k] (a : Corresponds ρ d M π) : AdicSystem ρ M := by
  intro ℓ hℓ
  obtain ⟨σ,_⟩ := exists_padicAlgCl_equiv ℓ (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl ℓ))
  refine ⟨⟨(IsAlgClosed.lift : k →ₐ[ℚ] PadicAlgCl ℓ).toRingHom⟩,⟨σ⟩,?_⟩
  intro v
  let _ := v.toAlgebra
  intro j
  have ha := extend_corresponds ρ a _ v
  rw [cyclotomic_simple]
  exact ⟨(a.simple _ v).1,ha.finite,fun τ => absolute_match _ ha ℓ j (padicMap ℓ) τ.toRingHom⟩

end
end Level23.Cell
