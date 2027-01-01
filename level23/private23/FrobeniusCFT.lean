import IdealCFT

/-! Arithmetic Frobenius on the original extension, with its sign fixed
by the residue power map. This compares the two models of the base field.
-/
open NumberField IsDedekindDomain
namespace Level23.Inductor
noncomputable section

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (E : IntermediateField ℚ L) (χ : E.fixingSubgroup →* ℂ)
    {p : ℕ} [Fact p.Prime] (ι : B →+* PadicAlgCl p)

def back := (equivalence E).symm.toRingEquiv

def transport (U : Idelic.Place E) : Idelic.Place (base E) :=
  HA34.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap (back E).toRingHom U

omit [IsGalois ℚ L] in
theorem norm_transport (U : Idelic.Place E) :
    (transport E U).asIdeal.absNorm = U.asIdeal.absNorm := by
  have h := HA34.OAI.NumberTheory.ExtendedRiemannHypothesis.absNorm_finPlaceEquiv (back E) U
  erw [HA34.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_apply (back E) U] at h
  exact h

omit [IsGalois ℚ L] in
theorem lies (U : Idelic.Place E) (he : HA34.OAI.NumberTheory.Transcendence.Arith.Local.finPlace (base E) ι = transport E U) :
    (primeAt ι L).LiesOver U.asIdeal := by
  constructor
  ext x
  have h := HA34.OAI.NumberTheory.Transcendence.Arith.Local.PlaceIdentification.norm
    (HA34.OAI.NumberTheory.Transcendence.Arith.Local.placeIdentification (base E) ι) (equivalence E x)
  rw [he] at h
  have h' := HA34.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap (back E).toRingHom U (equivalence E x)
  change HA34.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv (transport E U) _ =
    HA34.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv U ((equivalence E).symm (equivalence E x)) at h'
  rw [AlgEquiv.symm_apply_apply] at h'
  rw [← HA34.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_lt_one_iff U x, ← h', h]
  change _ ↔ algebraMap (𝓞 E) (𝓞 L) x ∈ primeAt ι L
  rw [prime_mem]
  rfl

theorem frob_norm (g : subgroup E)
    (hg : HA34.OAI.NumberTheory.Transcendence.Arith.Local.IsGeoFrobK (base E) ι (g⁻¹ : subgroup E)) (x : 𝓞 L) :
    ‖ι (emb L ((restrict E g).val x) - emb L x ^
      (HA34.OAI.NumberTheory.Transcendence.Arith.Local.finPlace (base E) ι).asIdeal.absNorm)‖ < 1 := by
  let _ : Algebra L B := (emb L).toAlgebra
  have hr : emb L ((restrict E g).val x) = g.val (emb L x) :=
    AlgEquiv.restrictNormal_commutes g.val L x
  obtain ⟨u,hu,hu'⟩ := hg
  have he : ι ((show A from HA34.OAI.NumberTheory.Transcendence.Arith.Local.resQ ι u) (g.val (emb L x))) = ι (emb L x) := by
    change HA34.OAI.NumberTheory.Transcendence.Arith.Local.resQ ι u = g.val⁻¹ at hu'
    rw [hu']
    exact congrArg ι (AlgEquiv.symm_apply_apply g.val _)
  have he' := (HA34.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply ι u (g.val (emb L x))).symm.trans he
  have hn : ‖ι (g.val (emb L x))‖ ≤ 1 := by rw [← hr]; exact integral_norm ι ((restrict E g).val • x)
  have h := hu.2 (ι (g.val (emb L x))) hn
  erw [he', HA34.OAI.NumberTheory.Transcendence.Arith.Local.resCard_eq_absNorm] at h
  rw [hr, map_sub, map_pow, norm_sub_rev]
  exact h

theorem frob_transport (U : Idelic.Place E)
    (he : HA34.OAI.NumberTheory.Transcendence.Arith.Local.finPlace (base E) ι = transport E U)
    (g : subgroup E) (hg : HA34.OAI.NumberTheory.Transcendence.Arith.Local.IsGeoFrobK (base E) ι (g⁻¹ : subgroup E)) :
    IsArithFrobAt (𝓞 E) (E.fixingSubgroupEquiv (restrict E g)) (primeAt ι L) := by
  have := lies E ι U he
  intro x
  have h := frob_norm E ι g hg x
  rw [he,norm_transport] at h
  apply (prime_mem ι _).mpr
  rw [← (primeAt ι L).over_def U.asIdeal]
  push_cast
  rw [map_sub,map_pow]
  exact h

end
end Level23.Inductor
