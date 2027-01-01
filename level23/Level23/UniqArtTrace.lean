module
public import Level23.UniqArtMatch

/-! A single trace at complex conjugation distinguishes all the simple
representations of this *fixed* quotient. No choice of a prime is required. -/
@[expose] public section
open scoped Classical ComplexConjugate
namespace Level23.Artin.CubicFamily.Split.ArtinExtension
noncomputable section
open ArtinMotive Representation Reciprocity Adelic.Uniform
local notation "Qbar" => AlgebraicClosure ℚ

def Kind.value : Kind → ℤ
  | .unit => 1
  | .sign => -1
  | .plane => 0

theorem Kind.value_injective : Function.Injective Kind.value := by
  intro d e
  cases d <;> cases e <;> decide

variable {m : Parameter} {k V W : Type} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k Absolute V} {τ : Representation k Absolute W}

omit [CharZero k] in
theorem trace_agrees (e : ρ.Equiv τ) (c : Absolute) :
    LinearMap.trace k V (ρ c) = LinearMap.trace k W (τ c) := by
  have he : e.toLinearEquiv.conj (ρ c) = τ c := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := e.toLinearEquiv.surjective x
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun (e.isIntertwining' c) y
  rw [← he,LinearMap.trace_conj']

variable (ι : Qbar →ₐ[ℚ] ℂ) (c : Absolute) (hc : ∀ x, ι (c x) = conj (ι x))

include hc in
theorem sign_at_conjugation (m : Parameter) :
    ((Equiv.Perm.sign (onto m c) : ℤˣ) : ℤ) = -1 := by
  have he := (odd m (ι.comp (Geom.embed m)).toRingHom (Geom.restrict m c)
    (Geom.restricted_conjugation m ι hc)).2
  rw [determinant_sign] at he
  change (((Equiv.Perm.sign (onto m c) : ℤˣ) : ℤ) : ℂ) = -1 at he
  exact_mod_cast he

include hc in
theorem plane_at_conjugation (m : Parameter) (F : Type) [Field F] :
    LinearMap.trace F (Plane F) (standard m F c) = 0 := by
  have he := (odd m (ι.comp (Geom.embed m)).toRingHom (Geom.restrict m c)
    (Geom.restricted_conjugation m ι hc)).1
  change LinearMap.trace ℂ (Plane ℂ) ((std (onto m c)).map (Int.castRingHom ℂ)).toLin' =
    0 at he
  rw [Matrix.trace_toLin'_eq,← AddMonoidHom.map_trace] at he
  have hh : (std (onto m c)).trace = 0 := (Int.cast_injective (α := ℂ))
    (he.trans (Int.cast_zero).symm)
  change LinearMap.trace F (Plane F) ((std (onto m c)).map (Int.castRingHom F)).toLin' = 0
  rw [Matrix.trace_toLin'_eq,← AddMonoidHom.map_trace,hh,map_zero]

include hc in
theorem trace_value {d : Kind} (e : ρ.Equiv (locus m (d.slot k)).toRepresentation) :
    LinearMap.trace k V (ρ c) = (d.value : k) := by
  cases d with
  | unit =>
    rw [trace_agrees (e.trans (constantEquiv m k))]
    change LinearMap.trace k k 1 = ((1 : ℤ) : k)
    rw [LinearMap.trace_one,Module.finrank_self,Nat.cast_one,Int.cast_one]
  | sign =>
    rw [trace_agrees (e.trans (alternatingEquiv m k))]
    change LinearMap.trace k k (sg k (onto m c) • 1) = ((-1 : ℤ) : k)
    rw [map_smul,LinearMap.trace_one,Module.finrank_self,Nat.cast_one,smul_eq_mul,mul_one,
      sg,sign_at_conjugation ι c hc]
  | plane =>
    rw [trace_agrees (e.trans (graphEquiv m none)),plane_at_conjugation ι c hc]
    exact Int.cast_zero.symm

include hc in
theorem single_trace (hk : (Geom.restrict m).ker ≤ ρ.ker) (hs : ρ.IsIrreducible)
    (hk' : (Geom.restrict m).ker ≤ τ.ker) (hs' : τ.IsIrreducible) :
    Nonempty (ρ.Equiv τ) ↔ LinearMap.trace k V (ρ c) = LinearMap.trace k W (τ c) := by
  refine ⟨fun ⟨e⟩ => trace_agrees e c,fun he => ?_⟩
  obtain ⟨d,⟨e⟩,_⟩ := classify ρ hk hs
  obtain ⟨t,⟨f⟩,_⟩ := classify τ hk' hs'
  rw [trace_value ι c hc e,trace_value ι c hc f] at he
  have hd : d = t := Kind.value_injective (Int.cast_injective (α := k) he)
  subst t
  exact ⟨e.trans f.symm⟩

theorem reciprocity_by_trace (h : System m) (J : Inducing h.datum)
    (hk : (Geom.restrict m).ker ≤ ρ.ker) (hs : ρ.IsIrreducible) :
    ∃! d : Kind, (∀ (j : Qbar →ₐ[ℚ] ℂ) (g : Absolute), (∀ x, j (g x) = conj (j x)) →
      LinearMap.trace k V (ρ g) = (d.value : k)) ∧
      Corresponds ρ d (artinFactors m (d.slot Qbar)) (partner h J (d.slot Qbar)) := by
  obtain ⟨d,a,hu⟩ := reciprocity h J ρ hk hs
  obtain ⟨e⟩ := a.model
  exact ⟨d,⟨fun j g hg => trace_value j g hg e,a⟩,fun t ht => hu t ht.2⟩

end
end Level23.Artin.CubicFamily.Split.ArtinExtension
