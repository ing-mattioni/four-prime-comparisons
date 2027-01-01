module
public import Level23.SplScheme
public import Level23.SplMatch
public import Level23.SplSlope
public import Level23.SplProduct
public import Level23.SplSignEndpoint

/-! Regular H⁰ of the splitting fields. See splitting122/SplittingFamily.lean
for the unconditional specialization of the system, with the CFT transfer. -/
@[expose] public section
open NumberField Filter Topology
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open Adelic.Uniform Reciprocity
local notation "Qbar" => AlgebraicClosure ℚ
variable {m : Parameter} (h : System m)

structure SplittingReciprocity : Prop where
  scheme : IsSplittingScheme m
  decomposition : ∀ (k : Type) [Field k] [CharZero k],
    Nonempty ((H m k).Equiv (regular m k))
  irreducible : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (W : Sub m k),
    W.toRepresentation.IsIrreducible ↔ ∃! d : Shape k, W = locus m d
  realization : ∀ J : Inducing h.datum, ∀ W : SimpleSpace m, W.toRepresentation.IsIrreducible →
    ∃! d : Shape Qbar, W = locus m d ∧
      Match W (preferred m d) (artinFactors m d) (partner h J d)
  occurrence : ∀ J : Inducing h.datum, ∀ d : Shape Qbar,
    Match (locus m d) (preferred m d) (artinFactors m d) (partner h J d)
  cycles : ∀ J : Inducing h.datum, ∀ T : Cycle m Qbar, T.Simple →
    ∃! d : Shape Qbar, T.part = locus m d ∧
      Match T.part T (artinFactors m d) (partner h J d)
  coefficient_field : ∀ {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K]
    (ι : k →+* K) (t : K),
    (∃ Q : Cycle m k, (Q.extend ι).part = locus m (.plane (some t))) ↔ t ∈ Set.range ι
  automorphic : AutomorphicReciprocity h
  sign : (central h).CuspidalUnitary ∧ (central h).Lfun = signL m ∧
      (central h).completed = signCompleted m
  endpoints : signL m 0 = (classNumber (E m) : ℂ) ∧
    signCompleted m 0 = (classNumber (E m) : ℂ) ∧
    signCompleted m 1 = (classNumber (E m) : ℂ)
  reflection : ∀ s, signCompleted m (1-s) = signCompleted m s
  zeta : SplittingZeta m
  finite : ∀ J : Inducing h.datum, ∀ p : Nat.Primes, (splittingFactors m).poly p =
    ((unit m).factors.poly p * (central h).factors.poly p) * (standardModel h J).factors.poly p ^ 2
  infinity : ∀ J : Inducing h.datum, ∀ s, (splittingFactors m).scale s =
    ((unit m).factors.scale s * (central h).factors.scale s) * (standardModel h J).factors.scale s ^ 2
  ordinary : ∀ J : Inducing h.datum, ∀ s : ℂ, 1 < s.re →
    dedekindZeta (L m) s = (riemannZeta s * (central h).Lfun s) * (standardModel h J).Lfun s ^ 2
  completed : ∀ J : Inducing h.datum, ∀ s : ℂ, 1 < s.re →
    dedekindScale (L m) s * dedekindZeta (L m) s =
      (completedRiemannZeta s * (central h).completed s) * (standardModel h J).completed s ^ 2
  meromorphic : ∀ J : Inducing h.datum, ∀ {Z Λ : ℂ → ℂ}, Meromorphic Z → Meromorphic Λ →
    (∀ s : ℂ, 1 < s.re → Z s = dedekindZeta (L m) s) →
    (∀ s : ℂ, 1 < s.re → Λ s = dedekindScale (L m) s * Z s) → ∀ s : ℂ,
    Z =ᶠ[𝓝[≠] s] ((unit m).Lfun * (central h).Lfun) * (standardModel h J).Lfun ^ 2 ∧
    Λ =ᶠ[𝓝[≠] s] ((unit m).completed * (central h).completed) * (standardModel h J).completed ^ 2

theorem splitting : SplittingReciprocity h :=
  ⟨scheme m,fun k _ _ => ⟨decomposition m k⟩,fun _ _ _ _ => all_simple m,
    every_summand h,fun J d => match_locus h J d _ (preferred_part m d),
    primitive h,descends_iff m,h.automorphic,
    ⟨(central h).unitary,Partner.quadratic_values h⟩,quadratic_endpoints m,sign_reflection m,
    splitting_zeta h,product_finite h,product_infinite h,ordinary_product h,completed_product h,
    product_germs h⟩

end
end Level23.Artin.CubicFamily.Split
