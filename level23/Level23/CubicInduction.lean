module
public import Level23.ArtinPlaces

/-!
The inducing line of the level-23 Artin representation.
The discriminant square root cuts out a quadratic subfield of the actual
splitting field. On its fixing subgroup, a character of exact order three
occurs on a line whose two coset translates give a basis. We retain the
same line and basis after pullback to the absolute Galois group.
-/

@[expose] public section
open NumberField IntermediateField
namespace Level23.Artin.CubicInduction
noncomputable section

/-- The discriminant square root in the splitting field. -/
def d : K := delta

theorem d_sq : d ^ 2 = -23 := by
  simpa only [map_pow, map_neg, map_ofNat] using! congrArg (algebraMap (𝓞 K) K) disc

theorem d_ne_neg : d ≠ -d := by
  intro h
  have hd : d = 0 := by linear_combination h / 2
  have hs := d_sq
  rw [hd] at hs
  norm_num at hs

def D : IntermediateField ℚ K := IntermediateField.adjoin ℚ {d}
def H : Subgroup G := D.fixingSubgroup

theorem fixed_H : IntermediateField.fixedField H = D :=
  IsGalois.fixedField_fixingSubgroup D

private theorem fixes_adjoin {L : Type*} [Field L] [Algebra ℚ L]
    (x : L) (g : Gal(L/ℚ)) :
    g ∈ (IntermediateField.adjoin ℚ ({x} : Set L)).fixingSubgroup ↔ g x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h ↦ h x (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)), ?_⟩
  intro h y hy
  exact IntermediateField.adjoin_induction (motive := fun z _ ↦ g z = z) ℚ
    (by simpa using h) (fun u ↦ g.commutes u)
    (fun z w _ _ hz hw ↦ by rw [map_add, hz, hw])
    (fun z _ hz ↦ by rw [map_inv₀, hz])
    (fun z w _ _ hz hw ↦ by rw [map_mul, hz, hw]) hy

theorem mem_H (g : G) : g ∈ H ↔ g d = d := fixes_adjoin d g

def rot : S := Equiv.swap 0 1 * Equiv.swap 1 2
def flip : S := Equiv.swap 0 1

/-- A rotation and a reflection of the root labels. -/
def a : G := (perm_bij.2 rot).choose
def t : G := (perm_bij.2 flip).choose

theorem perm_a : perm a = rot := (perm_bij.2 rot).choose_spec
theorem perm_t : perm t = flip := (perm_bij.2 flip).choose_spec

private theorem act_root (g : G) (i : Fin 3) : g (root i) = (root (perm g i) : K) :=
  congrArg (fun x : 𝓞 K ↦ (x : K)) (root_action g i).symm

private theorem d_as_product :
    d = ((root 0 : K) - root 1) * ((root 1 : K) - root 2) * ((root 2 : K) - root 0) := rfl

theorem a_mem : a ∈ H := by
  rw [mem_H, d_as_product]
  simp only [map_mul, map_sub, act_root, perm_a, show rot 0 = 1 by decide,
    show rot 1 = 2 by decide, show rot 2 = 0 by decide]
  ring

theorem t_action : t d = -d := by
  rw [d_as_product]
  simp only [map_mul, map_sub, act_root, perm_t, show flip 0 = 1 by decide,
    show flip 1 = 0 by decide, show flip 2 = 2 by decide]
  ring

theorem t_notMem : t ∉ H :=
  fun h ↦ d_ne_neg (((mem_H _).mp h).symm.trans t_action)

theorem t_sq : t * t = 1 := by
  apply perm_bij.1
  rw [map_mul, perm_t, map_one]
  decide +kernel

theorem a_cubed : a ^ 3 = 1 := by
  apply perm_bij.1
  rw [map_pow, perm_a, map_one]
  decide +kernel

theorem conjugate_a : t * a * t = a * a := by
  apply perm_bij.1
  rw [map_mul, map_mul, map_mul, perm_a, perm_t]
  decide +kernel

private theorem six (g : G) :
    g = 1 ∨ g = a ∨ g = a * a ∨ g = t ∨ g = t * a ∨ g = t * (a * a) := by
  have aux : ∀ s : S, s = 1 ∨ s = rot ∨ s = rot * rot ∨ s = flip ∨
      s = flip * rot ∨ s = flip * (rot * rot) := by decide +kernel
  simpa only [← perm_a, ← perm_t, ← map_mul, ← map_one perm, perm_bij.1.eq_iff] using aux (perm g)

theorem three (g : G) (hg : g ∈ H) : g = 1 ∨ g = a ∨ g = a * a := by
  have hta : ∀ h ∈ H, t * h ∉ H := fun h hh he ↦
    t_notMem (by simpa using H.mul_mem he (H.inv_mem hh))
  rcases six g with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact (t_notMem hg).elim
  · exact (hta a a_mem hg).elim
  · exact (hta _ (H.mul_mem a_mem a_mem) hg).elim

theorem card_H : Nat.card H = 3 := by
  classical
  have hs : (H : Set G) = ({1, a, a * a} : Set G) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨three x, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact H.one_mem
    · exact a_mem
    · exact H.mul_mem a_mem a_mem
  have ha : (1 : G) ≠ a := by
    rw [ne_eq, ← perm_bij.1.eq_iff, map_one, perm_a]
    decide +kernel
  have haa : (1 : G) ≠ a * a := by
    rw [ne_eq, ← perm_bij.1.eq_iff, map_one, map_mul, perm_a]
    decide +kernel
  have ha' : a ≠ a * a := by
    rw [ne_eq, ← perm_bij.1.eq_iff, map_mul, perm_a]
    decide +kernel
  change Nat.card ↥(H : Set G) = 3
  rw [hs, Nat.card_coe_set_eq]
  simp [ha, haa, ha']

theorem card_G : Nat.card G = 6 := by
  rw [Nat.card_congr (Equiv.ofBijective perm perm_bij), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  rfl

theorem index_H : H.index = 2 := by
  have h := H.index_mul_card
  rw [card_H, card_G] at h
  omega

theorem degree_D : Module.finrank ℚ D = 2 := by
  have h := Module.finrank_mul_finrank ℚ D K
  rw [← IsGalois.card_fixingSubgroup_eq_finrank D,
    ← IsGalois.card_aut_eq_finrank ℚ K, card_G] at h
  change Module.finrank ℚ D * Nat.card H = 6 at h
  rw [card_H] at h
  omega

/-- A left transversal of the quadratic fixing subgroup. -/
def r : Fin 2 → G := ![1, t]

theorem hr (g : G) : ∃! i : Fin 2, ∃ h : H, g = r i * h.val := by
  have h₀ : (∃ h : H, g = r 0 * h.val) ↔ g ∈ H := by
    change (∃ h : H, g = 1 * h.val) ↔ g ∈ H
    simp
  have h₁ : (∃ h : H, g = r 1 * h.val) ↔ g ∉ H := by
    constructor
    · rintro ⟨h, rfl⟩ hg
      exact t_notMem (by simpa [r] using H.mul_mem hg (H.inv_mem h.property))
    · intro hg
      have ht : t * g ∈ H := by
        rcases six g with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hg H.one_mem).elim
        · exact (hg a_mem).elim
        · exact (hg (H.mul_mem a_mem a_mem)).elim
        · rw [t_sq]; exact H.one_mem
        · rw [← mul_assoc, t_sq, one_mul]; exact a_mem
        · rw [← mul_assoc, t_sq, one_mul]; exact H.mul_mem a_mem a_mem
      exact ⟨⟨t * g, ht⟩, by change g = t * (t * g); rw [← mul_assoc, t_sq, one_mul]⟩
  by_cases hg : g ∈ H
  · refine ⟨0, h₀.mpr hg, ?_⟩
    intro i hi
    fin_cases i
    · rfl
    · exact (h₁.mp hi hg).elim
  · refine ⟨1, h₁.mpr hg, ?_⟩
    intro i hi
    fin_cases i
    · exact (hg (h₀.mp hi)).elim
    · rfl

/-- A primitive cube root of unity. -/
def z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (↑(3 : ℕ) : ℂ))

theorem z_primitive : IsPrimitiveRoot z 3 := Complex.isPrimitiveRoot_exp 3 (by decide)

theorem z_quad : z ^ 2 + z + 1 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (z_primitive.ne_one (by decide)))
  linear_combination z_primitive.pow_eq_one

/-- A vector spanning the inducing line for the quadratic subgroup. -/
def v : V := ![1, z ^ 2]

theorem rho_a : rho a v = z • v := by
  change complexStd perm a v = _
  rw [complexStd_apply, perm_a, show std rot = !![(-1 : ℤ), -1; 1, 0] by decide +kernel]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v]
  · linear_combination -z_quad
  · linear_combination -z_primitive.pow_eq_one

theorem rho_t : rho t v = ![z ^ 2, 1] := by
  change complexStd perm t v = _
  rw [complexStd_apply, perm_t, show std flip = !![(0 : ℤ), 1; 1, 0] by decide +kernel]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v]

private theorem scales (g : G) (hg : g ∈ H) : rho g v = (rho g v 0) • v := by
  rcases three g hg with rfl | rfl | rfl
  · simp [v]
  · rw [rho_a]
    simp [v]
  · rw [map_mul, Module.End.mul_apply, rho_a, map_smul, rho_a]
    simp [v, mul_assoc]

/-- The order-three character of Gal(K/ℚ(√−23)) afforded by the line ℂv. -/
def chi : H →* ℂ where
  toFun g := rho g.val v 0
  map_one' := by simp [v]
  map_mul' g h := by
    change rho (g.val * h.val) v 0 = rho g.val v 0 * rho h.val v 0
    rw [map_mul, Module.End.mul_apply, scales h.val h.property, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul, show v 0 = 1 from rfl, one_mul, mul_comm]

theorem hv (h : H) : rho h.val v = chi h • v := scales h.val h.property

theorem chi_a : chi ⟨a, a_mem⟩ = z := by
  change rho a v 0 = _
  rw [rho_a]
  simp [v]

theorem chi_cubed : chi ^ 3 = 1 := by
  ext h
  rw [MonoidHom.pow_apply, ← map_pow]
  have h3 : h ^ 3 = 1 := by
    apply Subtype.ext
    change h.val ^ 3 = (1 : G)
    rcases three h.val h.property with hh | hh | hh
    · rw [hh, one_pow]
    · rw [hh, a_cubed]
    · rw [hh, ← pow_two, ← pow_mul, Nat.mul_comm, pow_mul, a_cubed, one_pow]
  rw [h3, map_one, MonoidHom.one_apply]

theorem order_chi : orderOf chi = 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime chi_cubed
  intro h
  apply z_primitive.ne_one (by decide)
  rw [← chi_a, h, MonoidHom.one_apply]

theorem independent : LinearIndependent ℂ (fun i ↦ rho (r i) v) := by
  rw [linearIndependent_fin2]
  change rho t v ≠ 0 ∧ ∀ c : ℂ, c • rho t v ≠ rho 1 v
  rw [rho_t, map_one]
  refine ⟨fun h ↦ one_ne_zero (show (1 : ℂ) = 0 from congrFun h 1), ?_⟩
  intro c hc
  have hc₁ : c = z ^ 2 := by simpa [v] using congrFun hc 1
  have hc₀ : c * z ^ 2 = 1 := congrFun hc 0
  apply z_primitive.ne_one (by decide)
  rw [hc₁, ← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_succ, z_primitive.pow_eq_one, one_mul] at hc₀
  exact hc₀

/-- The eigenline and its other coset translate form a basis. -/
def b : Module.Basis (Fin 2) ℂ V :=
  basisOfLinearIndependentOfCardEqFinrank independent (by rw [Module.finrank_pi])

theorem hb (i : Fin 2) : b i = rho (r i) v := by
  rw [b, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The order-three character also gives monomial formulas for both translates. -/
theorem coset_action {g : G} {i j : Fin 2} {h : H} (he : g * r i = r j * h.val) :
    rho g (b i) = chi h • b j := by
  rw [hb, hb, ← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply,
    hv, map_smul]

/-- Pullback to the absolute Galois group. -/
def Dabs : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ {embedding d}
def Habs : Subgroup Absolute := H.comap restriction

theorem degree_Dabs : Module.finrank ℚ Dabs = 2 := by
  have he : D.map embedding = Dabs := by
    rw [D, IntermediateField.adjoin_map, Set.image_singleton, Dabs]
  rw [← he, ← (D.equivMap embedding).toLinearEquiv.finrank_eq, degree_D]

theorem Habs_eq : Habs = Dabs.fixingSubgroup := by
  let : Algebra K (AlgebraicClosure ℚ) := embedding.toAlgebra
  ext σ
  rw [Habs, Subgroup.mem_comap, mem_H, Dabs, fixes_adjoin]
  have hc : embedding (restriction σ d) = σ (embedding d) :=
    AlgEquiv.restrictNormal_commutes σ K d
  rw [← hc]
  exact ⟨congrArg embedding, fun he ↦ embedding.injective he⟩

theorem fixed_Habs : IntermediateField.fixedField Habs = Dabs := by
  let : IsGalois ℚ (AlgebraicClosure ℚ) := {}
  rw [Habs_eq, InfiniteGalois.fixedField_fixingSubgroup]

theorem index_Habs : Habs.index = 2 := by
  rw [Habs, H.index_comap_of_surjective restriction_surjective, index_H]

/-- A continuous character on the absolute fixing subgroup of the imaginary
quadratic subfield. -/
def chiAbs : Habs →* ℂ := chi.comp (restriction.subgroupComap H)

theorem chiAbs_continuous : Continuous chiAbs := by
  have hc : Continuous (restriction.subgroupComap H) :=
    (restriction_continuous.comp continuous_subtype_val).subtype_mk _
  exact (continuous_of_discreteTopology : Continuous chi).comp hc

theorem order_chiAbs : orderOf chiAbs = 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime
  · ext h
    rw [MonoidHom.pow_apply]
    exact (MonoidHom.pow_apply chi 3 (restriction.subgroupComap H h)).symm.trans
      (DFunLike.congr_fun chi_cubed _)
  · intro hn
    obtain ⟨σ, hσ⟩ := restriction_surjective a
    let s : Habs := ⟨σ, show restriction σ ∈ H from hσ.symm ▸ a_mem⟩
    have hs : restriction.subgroupComap H s = ⟨a, a_mem⟩ := Subtype.ext hσ
    apply z_primitive.ne_one (by decide)
    rw [← chi_a, ← hs]
    exact DFunLike.congr_fun hn s

theorem hvAbs (h : Habs) : absoluteRho h.val v = chiAbs h • v :=
  hv (restriction.subgroupComap H h)

/-- A pair of lifts of the two coset representatives in the finite Galois quotient. -/
def rAbs (i : Fin 2) : Absolute := (restriction_surjective (r i)).choose

theorem restriction_rAbs (i : Fin 2) : restriction (rAbs i) = r i :=
  (restriction_surjective (r i)).choose_spec

theorem hbAbs (i : Fin 2) : b i = absoluteRho (rAbs i) v := by
  rw [hb, absoluteRho_apply, restriction_rAbs]
  rfl

theorem hrAbs (σ : Absolute) :
    ∃! i : Fin 2, ∃ h : Habs, σ = rAbs i * h.val := by
  have hiff (i : Fin 2) : (∃ h : Habs, σ = rAbs i * h.val) ↔
      ∃ h : H, restriction σ = r i * h.val := by
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨restriction.subgroupComap H h, by rw [map_mul, restriction_rAbs]; rfl⟩
    · rintro ⟨h, he⟩
      have hh : (rAbs i)⁻¹ * σ ∈ Habs := by
        rw [Habs, Subgroup.mem_comap, map_mul, map_inv, restriction_rAbs, he, inv_mul_cancel_left]
        exact h.property
      exact ⟨⟨_, hh⟩, (mul_inv_cancel_left _ _).symm⟩
  simpa only [hiff] using hr (restriction σ)

end
end Level23.Artin.CubicInduction
