module
public import Level23.IdelicCharacter
public import Level23.IdelicInduction
public import Level23.Class23

/-!
# Orienting the ideal-class isomorphism by a Frobenius above 2

The orientation is chosen by the actual arithmetic Frobenius at P = (2,w),
which generates the class group. This normalization alone is not a
reciprocity theorem at all other primes.
-/
@[expose] public section
open NumberField Representation Level23.Monomial
open scoped nonZeroDivisors Classical Pointwise
namespace Level23.Artin.CubicInduction
noncomputable section

abbrev Cl := ClassGroup (𝓞 D)

def galH : Gal(K/D) ≃* H := D.fixingSubgroupEquiv.symm

theorem frob_above (U : Idelic.Place D) :
    ∃ Q : Ideal (𝓞 K), Q.IsMaximal ∧ Q.LiesOver U.asIdeal ∧
        ∃ σ : Gal(K/D), IsArithFrobAt (𝓞 D) σ Q := by
  obtain ⟨⟨Q,hQ,hp⟩⟩ := U.asIdeal.nonempty_primesOver (S := 𝓞 K)
  have hn := Ideal.ne_bot_of_liesOver_of_ne_bot U.ne_bot Q
  have : Finite ((𝓞 K) ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hn
  exact ⟨Q,hQ.isMaximal hn,hp,IsArithFrobAt.exists_of_isInvariant (𝓞 D) Gal(K/D) Q⟩

theorem frob_unique (U : Idelic.Place D) (Q W : Ideal (𝓞 K)) [Q.IsMaximal] [W.IsMaximal]
    [Q.LiesOver U.asIdeal] [W.LiesOver U.asIdeal] {σ τ : Gal(K/D)}
    (hσ : IsArithFrobAt (𝓞 D) σ Q) (hτ : IsArithFrobAt (𝓞 D) τ W) : σ = τ := by
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup U.asIdeal Q W Gal(K/D)
  have hσ' := IsArithFrobAt.conj hσ g
  have hcomm : g * σ = σ * g := by
    apply galH.injective
    apply chi_faithful
    rw [map_mul, map_mul, map_mul, map_mul, mul_comm]
  rw [hg, hcomm, mul_inv_cancel_right] at hσ'
  have hu := IsArithFrobAt.mul_inv_mem_inertia hσ' hτ
  rw [relative_inertia W, Subgroup.mem_bot, mul_inv_eq_one] at hu
  exact hu

theorem exists_unique_frob (U : Idelic.Place D) :
    ∃ σ : Gal(K/D), ∀ Q : Ideal (𝓞 K), Q.IsMaximal → Q.LiesOver U.asIdeal →
      ∀ τ : Gal(K/D), IsArithFrobAt (𝓞 D) τ Q → σ = τ := by
  obtain ⟨Q,hQ,hp,σ,hσ⟩ := frob_above U
  exact ⟨σ, fun W hW hw τ hτ => frob_unique U Q W hσ hτ⟩

def relativeFrob (U : Idelic.Place D) : H :=
  galH (exists_unique_frob U).choose

theorem relativeFrob_eq (U : Idelic.Place D) (Q : Ideal (𝓞 K)) [hQ : Q.IsMaximal]
    [hp : Q.LiesOver U.asIdeal] {σ : Gal(K/D)} (hσ : IsArithFrobAt (𝓞 D) σ Q) :
    relativeFrob U = galH σ :=
  congrArg galH ((exists_unique_frob U).choose_spec Q hQ hp σ hσ)

def placeTwo : Idelic.Place D :=
  ⟨P.val, Ideal.isPrime_of_irreducible_absNorm (by
    rw [norm_P, Nat.irreducible_iff_prime]; decide), nonZeroDivisors.coe_ne_zero P⟩

attribute [local instance] Ideal.Quotient.field

theorem frobTwo_ne : relativeFrob placeTwo ≠ 1 := by
  obtain ⟨Q,hQ,hp,σ,hσ⟩ := frob_above placeTwo
  rw [relativeFrob_eq placeTwo Q hσ, ← galH.map_one,
    galH.injective.ne_iff]
  rintro rfl
  have hcard : Nat.card ((𝓞 D) ⧸ Q.under (𝓞 D)) = 2 := by
    rw [← Q.over_def placeTwo.asIdeal]
    exact norm_P
  have hsq : reduced Q 0 = (reduced Q 0)^2 := by
    unfold reduced
    rw [← map_pow, Ideal.Quotient.eq]
    have he := hσ (root 0)
    change (1 : Gal(K/D)) • (root 0) - (root 0) ^ Nat.card ((𝓞 D) ⧸ Q.under (𝓞 D)) ∈ Q at he
    rw [hcard, one_smul] at he
    exact he
  have hr := reduced_eq Q 0
  rw [show (reduced Q 0)^3 = reduced Q 0 from
    (pow_succ _ 2).trans (by rw [← hsq, ← sq, ← hsq])] at hr
  simp at hr

def invCl : Cl ≃* Cl where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := mul_inv

theorem orientation_exists :
    ∃ e : Cl ≃* H, e (ClassGroup.mk0 P) = relativeFrob placeTwo := by
  obtain ⟨x,hx⟩ := classEquiv.surjective (relativeFrob placeTwo)
  rcases class_cases x with rfl|rfl|rfl
  · exact (frobTwo_ne (hx.symm.trans classEquiv.map_one)).elim
  · exact ⟨classEquiv,hx⟩
  · exact ⟨invCl.trans classEquiv,hx⟩

def oriented : Cl ≃* H := orientation_exists.choose

theorem oriented_P : oriented (ClassGroup.mk0 P) = relativeFrob placeTwo :=
  orientation_exists.choose_spec

theorem orientation_unique (e : Cl ≃* H) (h : e (ClassGroup.mk0 P) = relativeFrob placeTwo) :
    e = oriented := by
  apply MulEquiv.ext
  intro c
  rcases class_cases c with rfl|rfl|rfl
  · rw [map_one,map_one]
  · rw [h, oriented_P]
  · rw [map_inv,map_inv,h,oriented_P]

def orientedChi : Cl →* ℂ := chi.comp oriented.toMonoidHom

theorem orientedChi_injective : Function.Injective orientedChi :=
  chi_faithful.comp oriented.injective

theorem orientedChi_order : orderOf orientedChi = 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime
  · ext c
    rw [MonoidHom.pow_apply, ← map_pow, ← class_card, pow_card_eq_one', map_one]
    rfl
  · intro h
    apply P_class_ne_one
    apply orientedChi_injective
    rw [h]; rfl

theorem orientedChi_classify (ψ : Cl →* ℂ) (hne : ψ ≠ 1) :
    ψ = orientedChi ∨ ψ = orientedChi ^ 2 := by
  let χ := ψ.comp oriented.symm.toMonoidHom
  have hh (c : Cl) : χ (oriented c) = ψ c := by simp [χ]
  have hχ : χ ≠ 1 := fun h => hne (MonoidHom.ext fun c => (hh c).symm.trans (DFunLike.congr_fun h _))
  rcases chi_classify χ hχ with h|h
  · exact .inl (MonoidHom.ext fun c => (hh c).symm.trans (DFunLike.congr_fun h _))
  · exact .inr (MonoidHom.ext fun c => (hh c).symm.trans (DFunLike.congr_fun h _))

def orientedHecke : Idelic.C D →ₜ* ℂ := Idelic.classCharacter D orientedChi

theorem orientedHecke_order : orderOf orientedHecke = 3 :=
  (Idelic.orderOf_classCharacter D _).trans orientedChi_order

theorem orientedHecke_unitary (x : Idelic.C D) : ‖orientedHecke x‖ = 1 :=
  Idelic.norm_classCharacter D orientedChi x

theorem orientedHecke_unramified : Idelic.Unramified D orientedHecke :=
  Idelic.unramified D orientedChi

theorem orientedHecke_at_two (π : (placeTwo.adicCompletion D)ˣ)
    (hπ : Valued.v π.val = WithZero.exp (-1 : ℤ)) :
    orientedHecke (IdeleClassGroup.ofAdicCompletion (𝓞 D) D placeTwo π) =
      chi (relativeFrob placeTwo) := by
  rw [orientedHecke, Idelic.classCharacter_uniformizer D orientedChi placeTwo π hπ, ← oriented_P]
  rfl

theorem unramified_classification (ξ : Idelic.C D →ₜ* ℂ) (hξ : Idelic.Unramified D ξ)
    (hne : ξ ≠ 1) : ξ = orientedHecke ∨ ξ = orientedHecke ^ 2 := by
  obtain ⟨ψ,rfl⟩ := Idelic.exists_classCharacter D hξ
  have hp : ψ ≠ 1 := fun h => hne (by rw [h,map_one])
  rcases orientedChi_classify ψ hp with rfl|rfl
  · exact .inl rfl
  · exact .inr (map_pow (Idelic.classCharacter D) _ _)

theorem orientation_induces (ψ : Cl →* ℂ) (hne : ψ ≠ 1) :
    Nonempty ((ind H.subtype (line (ψ.comp oriented.symm.toMonoidHom))).Equiv rho) ∧
    Nonempty ((ind Habs.subtype (line ((ψ.comp oriented.symm.toMonoidHom).comp
      (restriction.subgroupComap H)))).Equiv absoluteRho) := by
  have hχ : ψ.comp oriented.symm.toMonoidHom ≠ 1 := by
    intro h
    apply hne
    apply MonoidHom.ext
    intro c
    simpa using DFunLike.congr_fun h (oriented c)
  exact ⟨any_nontrivial_induces _ hχ, any_nontrivial_induces_absolute _ hχ⟩

end
end Level23.Artin.CubicInduction
