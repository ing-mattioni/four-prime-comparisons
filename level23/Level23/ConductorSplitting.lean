module
public import Level23.ConductorCubic

/-!
# The standard representation for an arbitrary integral cubic

Starting from the polynomial alone, choose labels for the three roots in
its splitting field. Irreducibility implies that three divides the Galois
group order. When the discriminant is negative,
complex conjugation supplies the missing factor two. The resulting group is
S₃ and its standard representation is odd and irreducible.
-/

@[expose] public section

open NumberField Polynomial
open scoped Classical ComplexConjugate
namespace Level23.Artin
noncomputable section

/-- The integral cubic viewed over the rationals. -/
def rationalCubic (F : Cubic ℤ) : ℚ[X] := (Cubic.map (algebraMap ℤ ℚ) F).toPoly

abbrev cubicExtension (F : Cubic ℤ) := (rationalCubic F).SplittingField

local instance cubicNumberField (F : Cubic ℤ) : NumberField (cubicExtension F) :=
  NumberField.of_module_finite ℚ _

theorem rationalCubic_degree (F : Cubic ℤ) (ha : F.a = 1) :
    (rationalCubic F).natDegree = 3 :=
  Cubic.natDegree_of_a_ne_zero (by simp [Cubic.map, ha])

private theorem root_list {P : Cubic ℚ} (h : Irreducible P.toPoly)
    (r : Fin 3 ≃ P.toPoly.rootSet P.toPoly.SplittingField) :
    let E := P.toPoly.SplittingField
    (Cubic.map (algebraMap ℚ E) P).roots = {(r 0 : E), (r 1 : E), (r 2 : E)} := by
  let E := P.toPoly.SplittingField
  let x (i : Fin 3) : E := r i
  have hx : Function.Injective x := Subtype.val_injective.comp r.injective
  change (Cubic.map (algebraMap ℚ E) P).roots = {x 0, x 1, x 2}
  rw [Cubic.map_roots]
  have hd : ({x 0, x 1, x 2} : Multiset E).Nodup := by simp [hx.eq_iff]
  apply ((nodup_roots h.separable.map).ext hd).mpr
  intro y
  have hy : y ∈ (P.toPoly.map (algebraMap ℚ E)).roots ↔ y ∈ P.toPoly.rootSet E := by
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots]
  rw [hy]
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
  constructor
  · intro hm
    obtain ⟨i, hi⟩ := r.surjective ⟨y, hm⟩
    have e : y = x i := (congrArg Subtype.val hi).symm
    fin_cases i <;> first | exact .inl e | exact .inr (.inl e) | exact .inr (.inr e)
  · rintro (rfl | rfl | rfl) <;> exact (r _).property

/-- The labels, Vieta identities and faithful action are constructed in
the actual splitting field without an assumed Galois group. -/
theorem exists_cubicDatum (F : Cubic ℤ) (ha : F.a = 1) (h : Irreducible (rationalCubic F)) :
    ∃ T : CubicDatum (cubicExtension F), T.F = F := by
  let P := Cubic.map (algebraMap ℤ ℚ) F
  let f := rationalCubic F
  let E := cubicExtension F
  have : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := Gal.splits_ℚ_ℂ
  have hcard : Fintype.card (f.rootSet ℂ) = 3 :=
    (card_rootSet_eq_natDegree h.separable (IsAlgClosed.splits _)).trans (rationalCubic_degree F ha)
  let e := Fintype.equivFinOfCardEq hcard
  let σ : Gal(E/ℚ) →* S := e.permCongrHom.toMonoidHom.comp (Gal.galActionHom f ℂ)
  let r : Fin 3 ≃ f.rootSet E := e.symm.trans (Gal.rootsEquivRootsAux f ℂ).symm
  have hroot (i) : aeval (r i : E) F.toPoly = 0 := by
    rw [← aeval_map_algebraMap ℚ, ← Cubic.map_toPoly]
    exact (mem_rootSet.mp (r i).property).2
  let x (i : Fin 3) : 𝓞 E := ⟨r i, F.toPoly, Cubic.monic_of_a_eq_one ha, hroot i⟩
  have h₃ := root_list (P := P) h r
  have hP : P.a ≠ 0 := by simp [P, Cubic.map, ha]
  have ha' : algebraMap ℚ P.toPoly.SplittingField P.a = 1 := by rw [show P.a = 1 by simp [P, Cubic.map, ha], map_one]
  have hM (n : ℤ) : algebraMap ℚ E (algebraMap ℤ ℚ n) = (n : E) := by
    rw [show algebraMap ℤ ℚ n = (n : ℚ) by simp, map_intCast]
  refine ⟨⟨F, ha, x, ?_, ?_, ?_, σ, ?_, ?_⟩, rfl⟩
  · apply IsFractionRing.injective (𝓞 E) E
    rw [map_intCast, map_neg, map_add, map_add]
    rw [← hM]
    have h' := Cubic.b_eq_three_roots hP h₃
    rw [ha', one_mul] at h'
    exact h'
  · apply IsFractionRing.injective (𝓞 E) E
    rw [map_intCast, map_add, map_add, map_mul, map_mul, map_mul]
    rw [← hM]
    have h' := Cubic.c_eq_three_roots hP h₃
    rw [ha', one_mul] at h'
    exact h'
  · apply IsFractionRing.injective (𝓞 E) E
    rw [map_intCast, map_neg, map_mul, map_mul]
    rw [← hM]
    have h' := Cubic.d_eq_three_roots hP h₃
    rw [ha', one_mul] at h'
    exact h'
  · exact e.permCongr.injective.comp (Gal.galActionHom_injective f ℂ)
  · intro g i
    apply Subtype.ext
    change (r (e (Gal.galActionHom f ℂ g (e.symm i))) : E) = g (r i)
    simp only [r, Equiv.trans_apply, Equiv.symm_apply_apply]
    have aux (u : f.Gal) (z : f.rootSet ℂ) :
        (Gal.rootsEquivRootsAux f ℂ).symm (Gal.galActionHom f ℂ u z) =
          u • (Gal.rootsEquivRootsAux f ℂ).symm z :=
      (Gal.rootsEquivRootsAux f ℂ).symm_apply_apply _
    exact congrArg (fun z : f.rootSet E ↦ (z : E)) (aux g (e.symm i))

/-- For negative discriminant the root action realizes all permutations.
The two divisibility statements come from complex conjugation and the degree
of the irreducible polynomial respectively. -/
theorem cubic_symmetric_group (F : Cubic ℤ) (ha : F.a = 1)
    (h : Irreducible (rationalCubic F)) (hn : F.discr < 0)
    (T : CubicDatum (cubicExtension F)) (hT : T.F = F) : Function.Bijective T.σ := by
  let E := cubicExtension F
  have : IsGalois ℚ E := IsGalois.of_separable_splitting_field h.separable
  let τ : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨u, hu⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    τ.toRingHom (ComplexEmbedding.conjugate τ.toRingHom) (RingHom.ext_rat _ _)
  let c := u.symm
  have hc : ∀ x, τ (c x) = conj (τ x) := fun x ↦ DFunLike.congr_fun hu x
  have hc' : ComplexEmbedding.IsConj τ.toRingHom c := RingHom.ext fun x ↦ (hc x).symm
  have hne : c ≠ 1 := by
    have hd := (T.odd (hT.symm ▸ hn) τ.toRingHom c hc).2
    intro he
    rw [he, map_one] at hd
    norm_num at hd
  have hpow : c ^ 2 = 1 := by
    rw [sq]
    exact AlgEquiv.ext (ComplexEmbedding.isConj_apply_apply hc')
  have h₂ : 2 ∣ Nat.card Gal(E/ℚ) := by
    rw [← orderOf_eq_prime hpow hne]
    exact orderOf_dvd_natCard c
  have h₃ : 3 ∣ Nat.card Gal(E/ℚ) := by
    have hh := Gal.prime_degree_dvd_card h (by rw [rationalCubic_degree F ha]; decide)
    rwa [rationalCubic_degree F ha] at hh
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨T.faithful, ?_⟩
  apply le_antisymm (Nat.card_le_card_of_injective _ T.faithful)
  rw [Nat.card_eq_fintype_card (α := S), Fintype.card_perm, Fintype.card_fin]
  change 6 ≤ Nat.card Gal(E/ℚ)
  have hpos : 0 < Nat.card Gal(E/ℚ) := Nat.card_pos
  omega

/-- Starting with the coefficients alone, the standard S₃ representation
is irreducible, odd and has conductor equal to the absolute discriminant. -/
theorem squarefree_negative_cubic (F : Cubic ℤ) (ha : F.a = 1)
    (h : Irreducible (rationalCubic F)) (hs : Squarefree F.discr) (hn : F.discr < 0) :
    let _ : IsGalois ℚ (cubicExtension F) := IsGalois.of_separable_splitting_field h.separable
    ∃ T : CubicDatum (cubicExtension F), T.F = F ∧ Function.Bijective T.σ ∧
      (complexStd T.σ).IsIrreducible ∧ IsArtinConductor (complexStd T.σ) F.discr.natAbs ∧
      ∀ (τ : cubicExtension F →+* ℂ) (c : Gal(cubicExtension F/ℚ)),
        (∀ x, τ (c x) = conj (τ x)) →
        LinearMap.trace ℂ _ (complexStd T.σ c) = 0 ∧ LinearMap.det (complexStd T.σ c) = -1 := by
  let _ : IsGalois ℚ (cubicExtension F) := IsGalois.of_separable_splitting_field h.separable
  obtain ⟨T, hT⟩ := exists_cubicDatum F ha h
  have hb := cubic_symmetric_group F ha h hn T hT
  exact ⟨T, hT, hb, complexStd_irreducible _ hb.2,
    by simpa only [hT] using T.conductor (by rwa [hT]), T.odd (by rwa [hT])⟩

end
end Level23.Artin
