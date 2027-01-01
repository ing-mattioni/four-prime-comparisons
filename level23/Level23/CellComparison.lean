module
public import Level23.CellShift
public import Level23.CellArtDet
public import Level23.UniqArtMatch

/-! A weight-2j comparison. The determinant on inertia invariants is
formed after multiplying the Frobenius operator by p^j. The signs in
the gamma factors are those of complex conjugation before twisting,
as appropriate for the Hodge type (j,j). -/
@[expose] public section
open NumberField Polynomial
open scoped Classical TensorProduct
namespace Level23.Cell
noncomputable section
open Artin Artin.CubicFamily Artin.CubicFamily.Split ArtinExtension Reciprocity Adelic.Uniform

variable {m : Parameter} {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {M : Factors} {π : Partner m}

structure LocalData (R : Representation ℂ Gal(L m/ℚ) U)
    (j : ℕ) (D : Factors) (N a b : ℕ) : Prop where
  determinant : ∀ (p : Nat.Primes) (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p.val : ℤ)})] (g : Gal(L m/ℚ)), IsArithFrobAt ℤ g Q →
    ∃ h : ∀ x ∈ Geom.LocalFixed R (Q.inertia _), R g x ∈ Geom.LocalFixed R (Q.inertia _),
      (((p.val : ℂ)^j) • (R g).restrict h).charpoly.reverse = D.poly p
  conductor : IsArtinConductor R N
  realPlace : ∀ τ : L m →ₐ[ℚ] ℂ, ∃ c : Gal(L m/ℚ),
    (∀ x, τ (c x) = star (τ x)) ∧ (R c).charpoly = (X-1)^a * (X+1)^b
  arch : ∀ s, D.scale s = scaleOf N a b (s - j)

theorem local_data {R : Representation ℂ Gal(L m/ℚ) U} {N a b : ℕ}
    (h : Geom.ArithmeticData R M N a b) (j : ℕ) : LocalData R j (tate M j) N a b := by
  refine ⟨?_,h.conductor,h.parity,fun s => congrFun h.completion _⟩
  intro p Q hq hp g hg
  obtain ⟨u,he⟩ := h.finite p Q g hg
  refine ⟨u,?_⟩
  rw [LineB.Tate.restricted_scale,he]
  rfl

structure GlobalData (π : Partner m) (j : ℕ) (D : Factors) : Prop where
  automorphic : π.CuspidalUnitary
  finite : ∀ p : Nat.Primes, D.poly p = (π.factors.poly p).comp (C ((p.val : ℂ)^j) * X)
  infinity : ∀ s : ℂ, D.scale s = π.factors.scale (s - j)
  exists_pair : ∃ f Λ, Continuation j D f Λ
  reciprocity : ∀ f Λ, Continuation j D f Λ → ∀ s : ℂ,
    normal f s = π.Lfun (s - (weight j : ℂ)/2) ∧
    normal Λ s = π.completed (s - (weight j : ℂ)/2)

theorem global_data (he : M = π.factors) (j : ℕ) : GlobalData π j (tate M j) := by
  subst M
  exact ⟨π.unitary,fun _ => rfl,fun _ => rfl,(exact_shift π.valid j).1,(exact_shift π.valid j).2⟩

variable {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    (ρ : Representation k Absolute V)

structure AllWeights (d : Kind) (M : Factors) (π : Partner m) : Prop where
  artin : Corresponds ρ d M π
  global : ∀ j, GlobalData π j (tate M j)
  arithmetic :
    letI := artin.finite
    ∃! R : Representation k Gal(L m/ℚ) V, ρ = R.comp (Geom.restrict m) ∧
      ∀ ι : k →+* ℂ, letI := ι.toAlgebra
        ∀ j, LocalData (extend ℂ R) j (tate M j) π.conductor π.parities.1 π.parities.2

theorem all_weights {d : Kind} (h : Corresponds ρ d M π) : AllWeights ρ d M π := by
  have he : M = π.factors := by
    have hf := funext h.comparison.finite
    have ha := funext h.comparison.infinity
    exact (by cases M; exact congrArg₂ Factors.mk hf ha)
  have := h.finite
  obtain ⟨R,⟨hr,ha⟩,_⟩ := h.arithmetic
  refine ⟨h,global_data he, R,⟨hr,?_⟩,?_⟩
  · intro ι
    let _ := ι.toAlgebra
    exact fun j => local_data (ha ι) j
  · intro S hs
    apply MonoidHom.ext
    intro g
    obtain ⟨σ,rfl⟩ := Geom.restrict_surjective m g
    exact DFunLike.congr_fun (hs.1.symm.trans hr) σ

theorem pure_reciprocity (h : System m) (J : Inducing h.datum)
    (hk : (Geom.restrict m).ker ≤ ρ.ker) (hs : ρ.IsIrreducible) :
    ∃! d : Kind, AllWeights ρ d
      (artinFactors m (d.slot ℚ)) (partner h J (d.slot ℚ)) := by
  obtain ⟨d,hd,hu⟩ := ArtinExtension.reciprocity h J ρ hk hs
  have he (c : Kind) : artinFactors m (c.slot ℚ) = artinFactors m (c.slot (AlgebraicClosure ℚ)) ∧
      partner h J (c.slot ℚ) = partner h J (c.slot (AlgebraicClosure ℚ)) := by
    cases c <;> exact ⟨rfl,rfl⟩
  simp only [(he _).1,(he _).2]
  exact ⟨d,all_weights ρ hd,fun x hx => hu x hx.artin⟩

end
end Level23.Cell
