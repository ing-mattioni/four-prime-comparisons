module
public import Level23.FamAdeleFinite

/-! A common interface for the adelic lift of a nonzero weight-one cusp form
of positive level and quadratic nebentypus. -/
@[expose] public section
open NumberField IsDedekindDomain UpperHalfPlane
open scoped MatrixGroups
namespace Level23.Adelic.LevelN
noncomputable section

structure LiftProperties {N : ℕ} (f : Form N) (χ : DirichletCharacter ℂ N)
    (ω : IdeleClassGroup ℤ ℚ →ₜ* ℂ) : Prop where
  continuous : Continuous (lift f)
  bounded : ∃ C : ℝ, ∀ x : G A, ‖lift f x‖ ≤ C
  nonzero : lift f ≠ 0
  left : ∀ q x, lift f (diagonal q * x) = lift f x
  right : ∀ x k, arch k = 1 → finitePart k ∈ K1 N → lift f (x * k) = lift f x
  level_open : IsOpen (K1 N : Set (G F))
  level_compact : IsCompact (K1 N : Set (G F))
  restriction : ∀ z : ℍ, lift f (join (z.toSL2R : G ℝ) 1) = Real.sqrt z.im * f z
  rotation : ∀ (x : G A) (k : G ℝ), 0 < k.det.val → k • I = I →
    lift f (x * join k 1) = ((Real.sqrt k.det.val : ℂ) / denom k I) * lift f x
  action : ∀ u x, lift f (x * scalar2 u) = ω (QuotientGroup.mk u) * lift f x
  order : orderOf ω = 2
  unitary : ∀ x, ‖ω x‖ = 1
  sign : ω (IdeleClassGroup.ofCompletion ℤ ℚ infinity (-1)) = -1
  units : ∀ (v : Place) (r : (v.adicCompletion ℚ)ˣ), ‖pad v r.val‖ = 1 →
    ∀ d : ℤ, (prime v ∣ N → ‖(d : localRing v) * pad v r.val - 1‖ ≤ ‖(N : localRing v)‖) →
    (∀ w, w ≠ v → prime w ∣ N → ‖(d : localRing w) - 1‖ ≤ ‖(N : localRing w)‖) →
    ω (IdeleClassGroup.ofAdicCompletion ℤ ℚ v r) = χ d
  uniformizer : ∀ (v : Place) (d : ℤ),
    (prime v ∣ N → ‖(d : localRing v) - 1‖ ≤ ‖(N : localRing v)‖) →
    (∀ w, w ≠ v → prime w ∣ N →
      ‖(d : localRing w) - (prime v : localRing w)‖ ≤ ‖(N : localRing w)‖) →
    ω (IdeleClassGroup.ofAdicCompletion ℤ ℚ v (localPrime v)) = χ d
  unramified : ∀ {v : Place}, ¬ prime v ∣ N → ∀ r : (v.adicCompletion ℚ)ˣ, ‖pad v r.val‖ = 1 →
    ω (IdeleClassGroup.ofAdicCompletion ℤ ℚ v r) = 1
  prime : ∀ v : Place, ¬ Adelic.prime v ∣ N →
    ω (IdeleClassGroup.ofAdicCompletion ℤ ℚ v (localPrime v)) = χ (Adelic.prime v)

theorem properties {N : ℕ} [NeZero N] {f : Form N} {χ : DirichletCharacter ℂ N}
    (hf : f ≠ 0) (hχ : HasCharacter f χ) (hq : χ.IsQuadratic) :
    LiftProperties f χ (omega hf hχ) :=
  ⟨lift_continuous f, bounded f, nonzero f hf, left f, right f, K1_open N, level_compact N,
    restriction f, rotation f, omega_action hf hχ, omega_order hf hχ hq,
    omega_unitary hf hχ hq, omega_minus_one hf hχ, omega_units hf hχ,
    omega_prime_residue hf hχ, omega_unramified hf hχ, omega_prime hf hχ⟩

end
end Level23.Adelic.LevelN
