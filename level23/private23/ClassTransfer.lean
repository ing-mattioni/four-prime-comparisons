import FrobeniusCFT
import Level23.Class23Continue
import Level23.IdelicTransport

/-!
Comparison with the actual prime ideals of the original number field.
This also fixes the orientation of cubic reciprocity at every prime.
-/
open NumberField IsDedekindDomain
namespace Level23.Inductor
noncomputable section

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (E : IntermediateField ℚ L) (χ : E.fixingSubgroup →* ℂ)

theorem character_independent (hu : Unramified E χ) (U : Idelic.Place E)
    (Q W : Ideal (𝓞 L)) [Q.IsMaximal] [W.IsMaximal]
    [Q.LiesOver U.asIdeal] [W.LiesOver U.asIdeal] {σ τ : Gal(L/E)}
    (hs : IsArithFrobAt (𝓞 E) σ Q) (ht : IsArithFrobAt (𝓞 E) τ W) :
    χ (E.fixingSubgroupEquiv.symm σ) = χ (E.fixingSubgroupEquiv.symm τ) := by
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup U.asIdeal Q W Gal(L/E)
  have hc := IsArithFrobAt.conj hs g
  rw [hg] at hc
  have hh := IsArithFrobAt.mul_inv_mem_inertia hc ht
  have h := hu W (E.fixingSubgroupEquiv.symm (g * σ * g⁻¹ * τ⁻¹)) hh
  let ψ := χ.comp E.fixingSubgroupEquiv.symm.toMonoidHom
  change ψ (g * σ * g⁻¹ * τ⁻¹) = 1 at h
  change ψ σ = ψ τ
  rw [map_mul, map_mul, map_mul,
      mul_comm (ψ g) (ψ σ), mul_assoc (ψ σ), ← map_mul, mul_inv_cancel, map_one, mul_one] at h
  calc
    _ = ψ σ * ψ τ⁻¹ * ψ τ := by rw [mul_assoc, ← map_mul,inv_mul_cancel,map_one,mul_one]
    _ = ψ τ := by rw [h, one_mul]

theorem frob_value (hu : Unramified E χ) (U : Idelic.Place E)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver U.asIdeal]
    (σ : Gal(L/E)) (hs : IsArithFrobAt (𝓞 E) σ Q) :
    (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler (realized E χ) (transport E U) : ℂ) =
      χ (E.fixingSubgroupEquiv.symm σ) := by
  let v := transport E U
  let p := HA34.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime v
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let ι : B →+* PadicAlgCl p.val := HA34.OAI.NumberTheory.Transcendence.Arith.pointAt v
  have he : HA34.OAI.NumberTheory.Transcendence.Arith.Local.finPlace (base E) ι = transport E U := HA34.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt v
  have := lies E ι U he
  let g : subgroup E := HA34.OAI.NumberTheory.Transcendence.Arith.arithFrob v
  have hf := frob_transport E ι U he g (HA34.OAI.NumberTheory.Transcendence.Arith.arithFrobAt_spec (base E) ι)
  have hc := character_independent E χ hu U (primeAt ι L) Q hf hs
  rw [MulEquiv.symm_apply_apply] at hc
  rw [value E χ hu]
  exact hc

theorem unramified_reciprocity [IsTotallyComplex E] (hu : Unramified E χ) :
    ∃ c : ClassGroup (𝓞 E) →* ℂ, ∀ U : Idelic.Place E,
      ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.LiesOver U.asIdeal →
      ∀ σ : Gal(L/E), IsArithFrobAt (𝓞 E) σ Q →
      c (ClassGroup.mk0 (Idelic.prime E U)) = χ (E.fixingSubgroupEquiv.symm σ) := by
  let ψ := HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange (back E).toRingHom (realized E χ)
  have hψ (U : Idelic.Place E) : HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.Unramified ψ U :=
    HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.Unramified.baseChange (i := (back E).toRingHom)
      (unramified E χ hu (transport E U)) rfl
  obtain ⟨c,hc⟩ := class_euler ψ hψ
  refine ⟨c,fun U Q hQ ho σ hs => ?_⟩
  have he := HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.Unramified.euler_baseChange
    (i := (back E).toRingHom) (w := U) (unramified E χ hu (transport E U)) rfl
  erw [HA34.OAI.NumberTheory.Transcendence.Arith.FinPlace.relF_equiv (back E) U,pow_one] at he
  rw [hc]
  exact (congrArg B.val he).trans (frob_value E χ hu U Q σ hs)

open Artin Artin.CubicInduction in
theorem oriented_reciprocity (U : FinitePlaceD) :
    oriented (UClass U) = relativeFrob U := by
  let _ : IsTotallyComplex D := by
    refine ⟨fun v => InfinitePlace.not_isReal_iff_isComplex.mp ?_⟩
    intro hv
    let φ := InfinitePlace.embedding_of_isReal hv
    have h : φ rad ^ 2 = -23 := by rw [← map_pow,rad_sq,map_neg,map_ofNat]
    nlinarith [sq_nonneg (φ rad)]
  obtain ⟨c,hc⟩ := unramified_reciprocity D chi level_unramified
  apply reciprocity_from_character c _ U
  intro V
  obtain ⟨Q,hQ,hp,σ,hσ⟩ := frob_above V
  rw [relativeFrob_eq V Q hσ]
  exact hc V Q hQ hp σ hσ

end
end Level23.Inductor
