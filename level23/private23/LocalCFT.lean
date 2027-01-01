import GlobalCFT
import Level23.ConductorOdd
import Level23.KummerFamily
import Mathlib.RingTheory.Valuation.LocalSubring

/-! Local ramification, the Frobenius value, and the actual inducing lines. -/
open NumberField IsDedekindDomain
namespace Level23.Inductor
noncomputable section
open scoped Classical

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (E : IntermediateField ℚ L) (χ : E.fixingSubgroup →* ℂ)
    {p : ℕ} [Fact p.Prime] (ι : B →+* PadicAlgCl p)

abbrev ints (p : ℕ) [Fact p.Prime] := HA34.OAI.NumberTheory.Transcendence.Arith.Local.integers (PadicAlgCl p)

omit [IsGalois ℚ L] in
theorem integral_norm (x : 𝓞 L) : ‖ι (emb L x)‖ ≤ 1 := by
  let f := (ι.comp (emb L).toRingHom).toIntAlgHom
  have hi : IsIntegral ℤ (ι (emb L x)) := x.property.map f
  have ht : IsIntegral (ints p) (ι (emb L x)) := hi.tower_top
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  rw [← hy]
  exact HA34.OAI.NumberTheory.Transcendence.Arith.Local.norm_le_one y

def integralMap (L : Type) [Field L] [NumberField L] : 𝓞 L →+* ints p :=
  (ι.comp ((emb L).toRingHom.comp (algebraMap (𝓞 L) L))).codRestrict (ints p)
    (fun x => HA34.OAI.NumberTheory.Transcendence.Arith.Local.mem_integers.mpr (integral_norm ι x))

def primeAt (L : Type) [Field L] [NumberField L] : Ideal (𝓞 L) :=
  Ideal.comap (integralMap ι L) (IsLocalRing.maximalIdeal (ints p))

omit [IsGalois ℚ L] in
theorem prime_mem (x : 𝓞 L) : x ∈ primeAt ι L ↔ ‖ι (emb L x)‖ < 1 :=
  @HA34.OAI.NumberTheory.Transcendence.Arith.Local.mem_maximalIdeal_iff_norm (PadicAlgCl p) _ _ (integralMap ι L x)

instance prime_maximal (L : Type) [Field L] [NumberField L] : (primeAt ι L).IsMaximal := by
  have hi : (primeAt ι L).IsPrime := Ideal.comap_isPrime _ _
  apply hi.isMaximal
  intro he
  have h : (p : 𝓞 L) ∈ primeAt ι L := by
    rw [prime_mem]
    push_cast
    rw [map_natCast, map_natCast]
    exact HA34.OAI.NumberTheory.Transcendence.Arith.Local.norm_p_lt_one p (PadicAlgCl p)
  rw [he, Ideal.mem_bot] at h
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h

theorem inertia_restrict {g : subgroup E}
    (hg : g ∈ HA34.OAI.NumberTheory.Transcendence.Arith.inertiaAt (base E) ι) :
    (restrict E g).val ∈ (primeAt ι L).inertia Gal(L/ℚ) := by
  obtain ⟨u,hu,hu'⟩ := hg
  have hres : HA34.OAI.NumberTheory.Transcendence.Arith.Local.resQ ι u.val = g.val :=
    (HA34.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK (base E) ι u).symm.trans (congrArg Subtype.val hu')
  intro x
  have hx := (HA34.OAI.NumberTheory.Transcendence.Arith.Local.mem_inertia_iff_global ι u.val).mp hu (emb L x)
    (integral_norm ι x)
  rw [hres] at hx
  apply (prime_mem ι _).mpr
  change ‖ι (emb L ((res L g.val) x - x))‖ < 1
  rw [map_sub]
  let _ : Algebra L B := (emb L).toAlgebra
  have hr : emb L ((res L g.val) x) = g.val (emb L x) :=
    AlgEquiv.restrictNormal_commutes g.val L x
  rw [hr]
  exact hx

def Unramified : Prop :=
  ∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal] (h : E.fixingSubgroup),
    h.val ∈ Q.inertia Gal(L/ℚ) → χ h = 1

theorem unramified (hu : Unramified E χ) (v : HeightOneSpectrum (𝓞 (base E))) :
    HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.Unramified (realized E χ) v := by
  apply (unramified_iff E χ v).mpr
  intro g hg
  apply Subtype.ext
  change χ (restrict E g) = 1
  let _ : Fact (HA34.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime v).val.Prime := ⟨(HA34.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime v).property⟩
  let j : B →+* PadicAlgCl (HA34.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime v).val := HA34.OAI.NumberTheory.Transcendence.Arith.pointAt v
  exact @hu (primeAt j L) (prime_maximal j L) _ (inertia_restrict E j hg)

/-- Every arithmetic Euler value is the given finite character on the
restriction of the arithmetic Frobenius of the embedded field. -/
theorem value (hu : Unramified E χ) (v : HeightOneSpectrum (𝓞 (base E))) :
    (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler (realized E χ) v : ℂ) =
      χ (restrict E (HA34.OAI.NumberTheory.Transcendence.Arith.arithFrob v)) := by
  have hn := (unramified_iff E χ v).mp (unramified E χ hu v)
  have hc : HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.IsUnramified (galois E χ) v := hn
  rw [euler]
  unfold HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime
  rw [ite_eq_left hc]
  rfl

theorem level_unramified : Unramified Artin.CubicInduction.D Artin.CubicInduction.chi :=
  fun Q _ => Artin.CubicInduction.chi_unramified Q

open Artin Artin.CubicFamily in
theorem family_unramified (m : Parameter) (ψ : (Artin.CubicFamily.E m).fixingSubgroup →* ℂ) :
    Unramified (Artin.CubicFamily.E m) ψ := by
  intro Q hQ h hh
  obtain ⟨i,hi⟩ := inertia_common_label m Q
  have hh' : h.val = 1 := eq_one_of_fixed_letter (action m) (action_injective m)
    (Artin.CubicFamily.E m).fixingSubgroup
    ((IsGalois.card_fixingSubgroup_eq_finrank _).trans (oddInduced m).cubic)
    h.property ⟨i,hi h.val hh⟩
  rw [show h = 1 from Subtype.ext hh',map_one]

end
end Level23.Inductor
