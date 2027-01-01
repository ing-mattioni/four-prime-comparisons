module
public import Level23.GeoArch
public import Level23.GeoScalars

/-! Transport on the actual subspace of geometric functions. The
conductor uses all lower ramification groups, and the Euler determinant
is computed on the inertia invariants of the transported representation. -/
@[expose] public section
open NumberField Polynomial
open scoped Classical ComplexConjugate
namespace Level23.Artin.CubicFamily.Geom
noncomputable section
open Reciprocity

variable {m : Parameter}
variable {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

abbrev LocalFixed (R : Representation ℂ Gal(L m/ℚ) U) (H : Subgroup Gal(L m/ℚ)) :=
  Representation.invariants (R.comp H.subtype)

structure ArithmeticData [FiniteDimensional ℂ U] (R : Representation ℂ Gal(L m/ℚ) U)
    (D : Factors) (N a b : ℕ) : Prop where
  finite : ∀ (p : Nat.Primes) (Q : Ideal (𝓞 (L m))) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p.val : ℤ)})] (g : Gal(L m/ℚ)), IsArithFrobAt ℤ g Q →
    ∃ h : ∀ x ∈ LocalFixed R (Q.inertia _), R g x ∈ LocalFixed R (Q.inertia _),
      ((R g).restrict h).charpoly.reverse = D.poly p
  conductor : IsArtinConductor R N
  parity : ∀ τ : L m →ₐ[ℚ] ℂ, ∃ c : Gal(L m/ℚ), (∀ x, τ (c x) = conj (τ x)) ∧
    (R c).charpoly = (X-1)^a * (X+1)^b
  completion : D.scale = scaleOf N a b

namespace Transport
variable {R : Representation ℂ Gal(L m/ℚ) U} {S : Representation ℂ Gal(L m/ℚ) W}
  (e : R.Equiv S)

theorem exchange (g : Gal(L m/ℚ)) (x : U) : e (R g x) = S g (e x) :=
  LinearMap.congr_fun (e.isIntertwining' g) x

theorem mem (H : Subgroup Gal(L m/ℚ)) (x : U) :
    e x ∈ LocalFixed S H ↔ x ∈ LocalFixed R H := by
  simp only [LocalFixed,Representation.mem_invariants]
  exact forall_congr' (fun g => by
    change S g.val (e x) = e x ↔ R g.val x = x
    rw [← exchange]
    exact e.injective.eq_iff)

def fixed (H : Subgroup Gal(L m/ℚ)) : LocalFixed R H ≃ₗ[ℂ] LocalFixed S H where
  toFun x := ⟨e x.val,(mem e H _).mpr x.property⟩
  invFun x := ⟨e.symm x.val,(mem e H _).mp (by rw [e.apply_symm_apply]; exact x.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  map_add' x y := Subtype.ext (e.toLinearEquiv.map_add x.val y.val)
  map_smul' c x := Subtype.ext (e.toLinearEquiv.map_smul c x.val)

include e

theorem stability (H : Subgroup Gal(L m/ℚ)) (g : Gal(L m/ℚ))
    (h : ∀ x ∈ LocalFixed S H, S g x ∈ LocalFixed S H) :
    ∀ x ∈ LocalFixed R H, R g x ∈ LocalFixed R H := by
  intro x hx
  rw [← mem e,exchange]
  exact h _ ((mem e H _).mpr hx)

theorem defect (H : Subgroup Gal(L m/ℚ)) : fixedDefect R H = fixedDefect S H :=
  congrArg₂ Nat.sub e.toLinearEquiv.finrank_eq (fixed e H).finrank_eq

theorem exponent (Q : Ideal (𝓞 (L m))) : artinExponent R Q = artinExponent S Q := by
  simp only [artinExponent,swanExponent,defect e]

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]

theorem characteristic (g : Gal(L m/ℚ)) : (R g).charpoly = (S g).charpoly := by
  have he : e.toLinearEquiv.conj (R g) = S g := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := e.toLinearEquiv.surjective x
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    exact exchange e g y
  rw [← e.toLinearEquiv.charpoly_conj,he]

theorem restricted (H : Subgroup Gal(L m/ℚ)) (g : Gal(L m/ℚ))
    (h : ∀ x ∈ LocalFixed S H, S g x ∈ LocalFixed S H) :
    ((R g).restrict (stability e H g h)).charpoly = ((S g).restrict h).charpoly := by
  have he : (fixed e H).conj ((R g).restrict (stability e H g h)) = (S g).restrict h := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (fixed e H).surjective x
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    exact Subtype.ext (exchange e g y.val)
  rw [← (fixed e H).charpoly_conj,he]

theorem arithmetic {D : Factors} {N a b : ℕ} (h : ArithmeticData S D N a b) :
    ArithmeticData R D N a b := by
  refine ⟨?_,⟨h.conductor.1,?_⟩,?_,h.completion⟩
  · intro p Q hq hp g hg
    obtain ⟨hs,he⟩ := h.finite p Q g hg
    exact ⟨stability e _ _ hs,by rw [restricted e _ _ hs,he]⟩
  · intro p hp Q hq hQ
    rw [exponent e]
    exact h.conductor.2 p Q
  intro τ
  obtain ⟨c,hc,he⟩ := h.parity τ
  exact ⟨c,hc,(characteristic e c).trans he⟩
end Transport

def onSource (S : Representation ℂ Gal(L m/ℚ) W) (u : U ≃ₗ[ℂ] W) :
    Representation ℂ Gal(L m/ℚ) U :=
  u.symm.conjRingEquiv.toMonoidHom.comp S

def onSourceEquiv (S : Representation ℂ Gal(L m/ℚ) W) (u : U ≃ₗ[ℂ] W) :
    (onSource S u).Equiv S := by
  refine .mk u (fun g => ?_)
  apply LinearMap.ext
  intro x
  exact u.apply_symm_apply (S g (u x))

theorem descend_action (ρ : Representation ℂ Absolute U)
    (S : Representation ℂ Gal(L m/ℚ) W) (e : ρ.Equiv (S.comp (restrict m))) :
    ρ = (onSource S e.toLinearEquiv).comp (restrict m) := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro x
  apply e.toLinearEquiv.injective
  change e.toLinearEquiv (ρ g x) =
    e.toLinearEquiv (e.toLinearEquiv.symm (S (restrict m g) (e.toLinearEquiv x)))
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (e.isIntertwining' g) x

theorem quotient_unique {R S : Representation ℂ Gal(L m/ℚ) U}
    (h : R.comp (restrict m) = S.comp (restrict m)) : R = S := by
  apply MonoidHom.ext
  intro g
  obtain ⟨c,rfl⟩ := restrict_surjective m g
  exact DFunLike.congr_fun h c

theorem descended_data [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ Absolute U} {S : Representation ℂ Gal(L m/ℚ) W}
    (e : ρ.Equiv (S.comp (restrict m))) {D : Factors} {N a b : ℕ}
    (h : ArithmeticData S D N a b) :
    ∃! R : Representation ℂ Gal(L m/ℚ) U,
      ρ = R.comp (restrict m) ∧ ArithmeticData R D N a b :=
  ⟨onSource S e.toLinearEquiv,⟨descend_action ρ S e,
    Transport.arithmetic (onSourceEquiv S e.toLinearEquiv) h⟩,
    fun _ h' => quotient_unique (h'.1.symm.trans (descend_action ρ S e))⟩

end
end Level23.Artin.CubicFamily.Geom
