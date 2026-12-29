module
public import Level23.Absolute
public import Level23.Inertia
public import Level23.FrobCount

@[expose] public section

/-!
# An Artin representation for the level-23 eta product

Work on the finite Galois quotient of the splitting field. An Artin local
denominator is witnessed by coordinates on the inertia-fixed space and the
matrix in those coordinates of an arithmetic Frobenius lift. The witnesses
below apply to every choice of prime above p and every lift.
-/
open NumberField Polynomial OMA.P_mo_398280_R1_H4
open scoped Classical
namespace Level23.Artin
noncomputable section

abbrev V := Fin 2 → ℂ

def rho : Representation ℂ G V := complexStd perm

theorem irreducible : rho.IsIrreducible := complexStd_irreducible perm perm_bij.2

theorem faithful : Function.Injective rho := by
  intro g h he
  change Matrix.toLinAlgEquiv' ((std (perm g)).map (Int.castRingHom ℂ)) =
    Matrix.toLinAlgEquiv' ((std (perm h)).map (Int.castRingHom ℂ)) at he
  have hm := Matrix.toLinAlgEquiv'.injective he
  apply perm_bij.1
  apply std_injective
  ext i j
  have hx := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) hm
  change ((std (perm g) i j : ℤ) : ℂ) = ((std (perm h) i j : ℤ) : ℂ) at hx
  exact_mod_cast hx

theorem absolute_image : Set.range absoluteRho = Set.range rho := by
  ext x
  constructor
  · rintro ⟨σ,rfl⟩
    exact ⟨restriction σ,rfl⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨σ,rfl⟩ := restriction_surjective g
    exact ⟨σ,rfl⟩

theorem image_order : (Set.range absoluteRho).ncard = 6 := by
  rw [absolute_image, Set.ncard_range_of_injective faithful,
    Nat.card_congr (Equiv.ofBijective perm perm_bij), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  rfl

def Fixed (Q : Ideal (𝓞 K)) (v : V) : Prop :=
  ∀ t : G, t ∈ Q.inertia G → rho t v = v

/-- An injective coordinate map with image exactly the inertia invariants,
intertwining the matrix with Frobenius. The determinant is det(I − X M). -/
def LocalFactor (Q : Ideal (𝓞 K)) (g : G) (d : ℕ) (D : ℤ[X]) : Prop :=
  ∃ (B : (Fin d → ℂ) →ₗ[ℂ] V) (M : Matrix (Fin d) (Fin d) ℂ),
    Function.Injective B ∧ (∀ v, Fixed Q v ↔ ∃ x, B x = v) ∧
    (∀ x, rho g (B x) = B (M.mulVec x)) ∧ M.charpolyRev = D.map (Int.castRingHom ℂ)

theorem inertia_action (Q : Ideal (𝓞 K)) {t : G} (ht : t ∈ Q.inertia G) (i : Fin 3) :
    reduced Q (perm t i) = reduced Q i := by
  unfold reduced
  rw [root_action, Ideal.Quotient.eq]
  exact ht (root i)

theorem frob_action (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 K))
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {g : G} (hg : IsArithFrobAt ℤ g Q) (i : Fin 3) :
    reduced Q (perm g i) = reduced Q i ^ p := by
  unfold reduced
  rw [root_action, frob_reduction p Q hg]

theorem unramified {p : ℕ} [Fact p.Prime] (hn : p ≠ 23) (Q : Ideal (𝓞 K))
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] {t : G} (ht : t ∈ Q.inertia G) :
    t = 1 := by
  let := char_residue p Q
  apply perm_bij.1
  rw [map_one]
  exact Equiv.ext fun i ↦ reduced_inj hn Q (inertia_action Q ht i)

attribute [local instance] Ideal.Quotient.field

theorem frob_fixed {p : ℕ} [Fact p.Prime] (hn : p ≠ 23) (Q : Ideal (𝓞 K))
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] {g : G} (hg : IsArithFrobAt ℤ g Q) :
    (Finset.univ.filter (fun i ↦ perm g i = i)).card = rootCount p := by
  let := char_residue p Q
  have hi := reduced_inj hn Q
  exact frob_count p (reduced Q) hi (cubic_roots_of_injective _ hi (reduced_eq Q))
    (perm g) (frob_action p Q hg)

theorem matrix_factor (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (M.map (Int.castRingHom ℂ)).charpolyRev =
      (1 - C M.trace * X + C M.det * X^2).map (Int.castRingHom ℂ) := by
  simp [Matrix.charpolyRev, Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
  ring

private theorem stab_three : ∀ (i : Fin 3) (s : S), s ≠ 1 → s i = i →
    (Finset.univ.filter (fun j ↦ s j = j)).card = 1 ∧
    ∀ u : S, u i = i → u = 1 ∨ u = s := by decide +kernel

/-- At the discriminant prime, inertia acts by a transposition. Every
Frobenius lift acts trivially on the resulting invariant line. -/
theorem ramified_line (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(23 : ℤ)})] {g : G} (hg : IsArithFrobAt ℤ g Q) :
    ∃ w : V, w ≠ 0 ∧ (∀ v, Fixed Q v ↔ ∃ c : ℂ, v = c • w) ∧
      ∀ v, Fixed Q v → rho g v = v := by
  let := char_residue 23 Q
  obtain ⟨i,hi⟩ := common_fixed_point (reduced Q) (reduced_eq Q)
    (by simpa [reduced] using congrArg (Ideal.Quotient.mk Q) sum_roots)
  obtain ⟨t,ht,ht1⟩ := inertia23 Q delta disc
  have hn : perm t ≠ 1 := fun h ↦ ht1 (perm_bij.1 (h.trans (map_one perm).symm))
  obtain ⟨hc,hu⟩ := stab_three i (perm t) hn (hi _ (.inr (inertia_action Q ht)))
  have act_eq (v : V) (hv : rho t v = v) (u : G) (hui : perm u i = i) : rho u v = v := by
    rcases hu (perm u) hui with h|h
    · have h1 := perm_bij.1 (h.trans (map_one perm).symm)
      rw [h1, map_one]
      rfl
    · rw [perm_bij.1 h]
      exact hv
  obtain ⟨w,hw,hw'⟩ := std_fixed_line (perm t) hc
  refine ⟨w,hw,fun v ↦ ⟨fun h ↦ (hw' v).mp (h t ht), ?_⟩, ?_⟩
  · intro h u hu'
    exact act_eq v ((hw' v).mpr h) u (hi _ (.inr (inertia_action Q hu')))
  · intro v hv
    exact act_eq v (hv t ht) g (hi _ (.inl (frob_action 23 Q hg)))

end
end Level23.Artin
