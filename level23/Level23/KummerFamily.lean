module

public import Level23.MonomialSimple
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# An arithmetic family of monomial representations of unbounded dimension

For a prime p, let K be the splitting field of X^p − 2 over ℚ. Choose a root α
and a primitive p-th root of unity ζ in K. The subgroup fixing ζ has index
p − 1 and acts on α by a nontrivial Kummer character. Its conjugate
characters separate the cosets, giving an irreducible induced representation.
-/

@[expose] public section

namespace Level23.KummerFamily
noncomputable section

open Polynomial Representation
open scoped Classical

variable (p : ℕ)

def polynomial : ℚ[X] := X ^ p - C 2

abbrev K := (polynomial p).SplittingField
abbrev G := Gal(K p/ℚ)

theorem irreducible_polynomial (hp : p.Prime) : Irreducible (polynomial p) := by
  apply X_pow_sub_C_irreducible_of_prime hp
  intro b hb
  have hh := congrArg (padicValRat 2) hb
  have h2 : padicValRat 2 2 = 1 := by simpa using padicValRat.self (by decide : 1 < 2)
  rw [padicValRat.pow, h2] at hh
  have h : (p : ℤ) ∣ 1 := ⟨_,hh.symm⟩
  have h' : p ∣ 1 := by exact_mod_cast h
  exact hp.not_dvd_one h'

theorem power_degree (hp : p.Prime) {L : Type*} [Field L] [NumberField L] {x : L}
    (hx : x^p = 2) : p ≤ Module.finrank ℚ L := by
  have he : polynomial p = minpoly ℚ x := by
    refine minpoly.eq_of_irreducible_of_monic (irreducible_polynomial p hp) ?_
      (monic_X_pow_sub_C _ hp.ne_zero)
    simp [polynomial, hx]
  have h := minpoly.natDegree_le (A := ℚ) x
  rwa [← he, polynomial, natDegree_X_pow_sub_C] at h

theorem primitive_of_power (hp : p.Prime) {L : Type*} [Field L] {x : L}
    (hx : x^p = 1) (hne : x ≠ 1) : IsPrimitiveRoot x p :=
  isPrimitiveRoot_of_mem_nthRootsFinset hp ((mem_nthRootsFinset hp.pos _).mpr hx) hne

theorem root_power (y : (polynomial p).rootSet (K p)) : y.val^p = 2 := by
  have hh := (mem_rootSet.mp y.property).2
  simpa [polynomial, sub_eq_zero] using hh

theorem pair_exists (hp : p.Prime) : ∃ α ζ : K p, α^p = 2 ∧ IsPrimitiveRoot ζ p := by
  have hc : Fintype.card ((polynomial p).rootSet (K p)) = p := by
    rw [card_rootSet_eq_natDegree (irreducible_polynomial p hp).separable
      (SplittingField.splits _), polynomial, natDegree_X_pow_sub_C]
  have hnt : Nontrivial ((polynomial p).rootSet (K p)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (hc.symm ▸ hp.one_lt)
  obtain ⟨a,b,hab⟩ := exists_pair_ne ((polynomial p).rootSet (K p))
  have hr := root_power p
  have hn : a.val ≠ 0 := by
    intro h
    have ha := hr a
    rw [h, zero_pow hp.ne_zero] at ha
    norm_num at ha
  refine ⟨a.val,b.val/a.val,hr a,primitive_of_power p hp ?_ ?_⟩
  · rw [div_pow, hr, hr, div_self (by norm_num)]
  · exact fun h ↦ hab (Subtype.ext ((div_eq_one_iff_eq hn).mp h).symm)

variable [hp : Fact p.Prime]

instance numberK : NumberField (K p) := NumberField.of_module_finite ℚ (K p)

instance galoisK : IsGalois ℚ (K p) :=
  IsGalois.of_separable_splitting_field (irreducible_polynomial p hp.out).separable

def alpha : K p := (pair_exists p hp.out).choose
def zeta : K p := (pair_exists p hp.out).choose_spec.choose

theorem alpha_power : alpha p ^ p = 2 := (pair_exists p hp.out).choose_spec.choose_spec.1
theorem primitive : IsPrimitiveRoot (zeta p) p := (pair_exists p hp.out).choose_spec.choose_spec.2

theorem alpha_ne : alpha p ≠ 0 := by
  intro h
  have he := alpha_power p
  rw [h, zero_pow hp.out.ne_zero] at he
  norm_num at he

def cyclo : IntermediateField ℚ (K p) := IntermediateField.adjoin ℚ {zeta p}
def rotations : Subgroup (G p) := (cyclo p).fixingSubgroup

theorem degree : Module.finrank ℚ (cyclo p) = p-1 := by
  rw [cyclo, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (zeta p)),
    ← cyclotomic_eq_minpoly_rat (primitive p) hp.out.pos, natDegree_cyclotomic,
    Nat.totient_prime hp.out]

theorem index : (rotations p).index = p-1 := by
  rw [rotations, ← IntermediateField.finrank_eq_fixingSubgroup_index, degree]

theorem alpha_not_mem : alpha p ∉ cyclo p := by
  intro h
  have hh : (⟨alpha p,h⟩ : cyclo p)^p = 2 := by
    apply Subtype.ext
    rw [show (2 : cyclo p) = (1:cyclo p) + 1 by norm_num]
    change (alpha p)^p = (1:K p) + 1
    rw [one_add_one_eq_two, alpha_power]
  have : NumberField (cyclo p) := NumberField.of_module_finite ℚ _
  have hl := power_degree p hp.out hh
  rw [degree] at hl
  have := hp.out.pos
  omega

theorem mem_rotations (g : G p) : g ∈ rotations p ↔ g (zeta p) = zeta p := by
  rw [rotations, cyclo, IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h ↦ h _ (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)), ?_⟩
  intro h y hy
  exact IntermediateField.adjoin_induction (motive := fun z _ ↦ g z = z) ℚ
    (by simpa using h) (fun u ↦ g.commutes u)
    (fun z w _ _ hz hw ↦ by rw [map_add, hz, hw])
    (fun z _ hz ↦ by rw [map_inv₀, hz])
    (fun z w _ _ hz hw ↦ by rw [map_mul, hz, hw]) hy

theorem fixes_unity (h : rotations p) (x : K p) (hx : x^p = 1) : h.val x = x := by
  obtain ⟨i,_,rfl⟩ := (primitive p).eq_pow_of_pow_eq_one hx
  rw [map_pow, (mem_rotations p _).mp h.property]

instance rotations_normal : (rotations p).Normal where
  conj_mem g hg u := by
    apply (mem_rotations p _).mpr
    change u (g (u.symm (zeta p))) = zeta p
    have hh := fixes_unity p ⟨g,hg⟩ (u.symm (zeta p))
      (by rw [← map_pow, (primitive p).pow_eq_one, map_one])
    change g (u.symm (zeta p)) = _ at hh
    rw [hh, u.apply_symm_apply]

/-- Every conjugate of α differs from α by a p-th root of unity. -/
def ratio (g : G p) := g (alpha p) / alpha p

theorem ratio_power (g : G p) : ratio p g ^ p = 1 := by
  rw [ratio, div_pow, ← map_pow, alpha_power, map_ofNat, div_self (by norm_num)]

theorem moved : ∃ h : rotations p, ratio p h.val ≠ 1 := by
  by_contra! hh
  apply alpha_not_mem p
  rw [← IsGalois.fixedField_fixingSubgroup (cyclo p), IntermediateField.mem_fixedField_iff]
  intro g hg
  exact (div_eq_one_iff_eq (alpha_ne p)).mp (hh ⟨g,hg⟩)

def embedding : K p →ₐ[ℚ] ℂ := IsAlgClosed.lift

theorem ratio_mul (h : rotations p) (g : G p) :
    ratio p (h.val * g) = ratio p h.val * ratio p g := by
  have hh := fixes_unity p h (ratio p g) (ratio_power p g)
  change h.val (g (alpha p) / alpha p) = _ at hh
  rw [map_div₀] at hh
  change h.val (g (alpha p)) / alpha p = h.val (alpha p) / alpha p * ratio p g
  rw [← hh]
  field_simp [alpha_ne p, map_ne_zero_iff _ h.val.injective]

/-- Kummer character of the subgroup fixing the p-th roots of unity. -/
def chi : rotations p →* ℂ where
  toFun h := embedding p (ratio p h.val)
  map_one' := by
    change embedding p (alpha p / alpha p) = 1
    rw [div_self (alpha_ne p), map_one]
  map_mul' h g := by
    rw [Subgroup.coe_mul, ratio_mul, map_mul]

theorem chi_power (g : rotations p) : chi p g ^ p = 1 := by
  change embedding p _ ^ p = 1
  rw [← map_pow, ratio_power p, map_one]

theorem chi_nontrivial : chi p ≠ 1 := by
  obtain ⟨h,hh⟩ := moved p
  intro he
  apply hh
  apply (embedding p).injective
  change chi p h = _
  rw [he, map_one]
  rfl

theorem order_chi : orderOf (chi p) = p := by
  have he : chi p ^ p = 1 := by
    ext h
    simpa using chi_power p h
  exact (hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one he)).resolve_left
    (fun h ↦ chi_nontrivial p (orderOf_eq_one_iff.mp h))

def conjugate (h : rotations p) (g : G p) : rotations p :=
  ⟨g⁻¹ * h.val * g, by
    simpa using (rotations_normal p).conj_mem h.val h.property g⁻¹⟩

theorem conjugate_ratio (h : rotations p) (g : G p) :
    ratio p (conjugate p h g).val = g.symm (ratio p h.val) := by
  have hg : ratio p g ≠ 0 :=
    div_ne_zero (map_ne_zero_iff g g.injective |>.mpr (alpha_ne p)) (alpha_ne p)
  apply g.injective
  change g (g.symm (h.val (g (alpha p))) / alpha p) = _
  rw [map_div₀, g.apply_symm_apply, g.apply_symm_apply,
    ← div_div_div_cancel_right₀ (alpha_ne p)]
  change ratio p (h.val * g) / ratio p g = _
  rw [ratio_mul, mul_div_cancel_right₀ _ hg]

abbrev Axis := G p ⧸ rotations p

def chart : Monomial.Chart (rotations p) (Axis p) := Monomial.Chart.quotient _

theorem axis_card : Fintype.card (Axis p) = p-1 := by
  rw [← Nat.card_eq_fintype_card]
  exact index p

theorem cosets_distinct (i j : Axis p)
    (he : ((chart p).r i).symm (zeta p) = ((chart p).r j).symm (zeta p)) : i = j := by
  have hh : (QuotientGroup.mk (((chart p).r i)⁻¹) : Axis p) =
      QuotientGroup.mk (((chart p).r j)⁻¹) := by
    apply QuotientGroup.eq.mpr
    rw [inv_inv, mem_rotations]
    change (chart p).r i (((chart p).r j).symm (zeta p)) = _
    rw [← he, AlgEquiv.apply_symm_apply]
  rw [QuotientGroup.mk_inv, QuotientGroup.mk_inv] at hh
  exact (QuotientGroup.out_eq' i).symm.trans ((inv_injective hh).trans (QuotientGroup.out_eq' j))

/-- A single nontrivial translation distinguishes every pair of conjugates. -/
theorem separates : (chart p).Separates (chi p) := by
  obtain ⟨h,hh⟩ := moved p
  have hprim := primitive_of_power p hp.out (ratio_power p h.val) hh
  obtain ⟨m,_,hm⟩ := hprim.eq_pow_of_pow_eq_one (primitive p).pow_eq_one
  intro i j hij
  refine ⟨h.val, fun a ↦ conjugate p h ((chart p).r a), ?_, ?_⟩
  · intro a
    change h.val * _ = _ * (_⁻¹ * h.val * _)
    rw [← mul_assoc, mul_inv_cancel_left]
  · intro he
    change embedding p (ratio p (conjugate p h _).val) =
      embedding p (ratio p (conjugate p h _).val) at he
    have hu := (embedding p).injective he
    rw [conjugate_ratio, conjugate_ratio] at hu
    apply hij
    apply cosets_distinct p
    rw [← hm, map_pow, map_pow, hu]

def rho : Representation ℂ (G p) (Axis p → ℂ) := (chart p).model (chi p)

theorem irreducible : (rho p).IsIrreducible :=
  (chart p).irreducible (chi p) (separates p)

def induction : (ind (rotations p).subtype (Monomial.line (chi p))).Equiv (rho p) :=
  (chart p).toModel (chi p)

theorem rank : Module.finrank ℂ (Axis p → ℂ) = p - 1 := by
  rw [Module.finrank_pi, axis_card]

theorem chi_injective : Function.Injective (chi p) := by
  apply (injective_iff_map_eq_one _).mpr
  intro h hh
  have hr : h.val (alpha p) = alpha p := by
    apply (div_eq_one_iff_eq (alpha_ne p)).mp
    apply (embedding p).injective
    rw [map_one]
    exact hh
  apply Subtype.ext
  apply AlgEquiv.ext
  intro w
  suffices hh : h.val.toAlgHom = (1 : G p).toAlgHom by exact DFunLike.congr_fun hh w
  apply AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet (polynomial p))
  intro x hx
  have hx' : x^p = 2 := root_power p ⟨x,hx⟩
  have hc := fixes_unity p h (x/alpha p)
    (by rw [div_pow, hx', alpha_power, div_self (by norm_num)])
  rw [map_div₀, hr] at hc
  exact (div_left_inj' (alpha_ne p)).mp hc

theorem rotations_card : Nat.card (rotations p) = p := by
  let f : rotations p → ↥(nthRootsFinset p (1 : K p)) :=
    fun h ↦ ⟨ratio p h.val, (mem_nthRootsFinset hp.out.pos _).mpr (ratio_power p h.val)⟩
  have hf : Function.Injective f := by
    intro g h he
    apply chi_injective p
    exact congrArg (embedding p) (congrArg Subtype.val he)
  have hu := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, (primitive p).card_nthRootsFinset, ← Nat.card_eq_fintype_card] at hu
  obtain ⟨h,hh⟩ := moved p
  have hne : h ≠ 1 := by
    intro he
    rw [he] at hh
    exact hh (div_self (alpha_ne p))
  have ho : orderOf h = p := by
    apply (hp.out.eq_one_or_self_of_dvd _ _).resolve_left (fun h1 ↦ hne (orderOf_eq_one_iff.mp h1))
    apply orderOf_dvd_of_pow_eq_one
    apply chi_injective p
    rw [map_pow, chi_power, map_one]
  have hl := orderOf_dvd_natCard h
  rw [ho] at hl
  exact le_antisymm hu (Nat.le_of_dvd Nat.card_pos hl)

theorem galois_card : Nat.card (G p) = (p-1)*p := by
  rw [← (rotations p).index_mul_card, index, rotations_card]

theorem faithful : Function.Injective (rho p) := by
  let D := chart p
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  have he : D.col (chi p) g = D.col (chi p) 1 := by
    have hh := D.model_col (chi p) g 1
    rw [mul_one] at hh
    change D.model (chi p) g = 1 at hg
    rw [hg] at hh
    exact hh.symm
  have hc := congrFun he (D.idx g)
  have hi : D.idx g = D.idx 1 := by
    by_contra hn
    have hz : chi p (D.part g) ≠ 0 := by
      intro h
      have hh := chi_power p (D.part g)
      rw [h, zero_pow hp.out.ne_zero] at hh
      exact zero_ne_one hh
    simp [Monomial.Chart.col, Pi.basisFun_apply, hn, hz] at hc
  have hpart : D.part g = D.part 1 := by
    apply chi_injective p
    simpa [Monomial.Chart.col, hi] using hc
  exact (D.decompose g).trans (by rw [hi,hpart]; exact (D.decompose 1).symm)

abbrev Absolute := Gal(AlgebraicClosure ℚ/ℚ)

def incl : K p →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift

local instance : Algebra (K p) (AlgebraicClosure ℚ) := (incl p).toAlgebra

def restriction : Absolute →* G p := AlgEquiv.restrictNormalHom (K p)

theorem restriction_surjective : Function.Surjective (restriction p) :=
  AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := K p) (AlgebraicClosure ℚ)

theorem restriction_continuous : Continuous (restriction p) := by
  apply continuous_of_continuousAt_one (restriction p)
  apply continuousAt_def.mpr
  intro N hN
  rw [map_one] at hN
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨(incl p).fieldRange, Module.Finite.equiv (incl p).equivFieldRange.toLinearEquiv, ?_⟩
  intro σ hσ
  have he : restriction p σ = 1 := by
    apply AlgEquiv.ext
    intro x
    apply (algebraMap (K p) (AlgebraicClosure ℚ)).injective
    refine (AlgEquiv.restrictNormal_commutes σ (K p) x).trans ?_
    exact hσ ⟨incl p x,x,rfl⟩
  change restriction p σ ∈ N
  rw [he]
  exact mem_of_mem_nhds hN

def absoluteRho : Representation ℂ Absolute (Axis p → ℂ) := (rho p).comp (restriction p)

theorem absolute_continuous [TopologicalSpace (Module.End ℂ (Axis p → ℂ))] :
    Continuous (absoluteRho p) :=
  (continuous_of_discreteTopology : Continuous (rho p)).comp (restriction_continuous p)

theorem absolute_finite : (Set.range (absoluteRho p)).Finite := by
  apply (Set.finite_range (rho p)).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨restriction p g, rfl⟩

theorem absolute_card : Nat.card (Set.range (absoluteRho p)) = (p-1)*p := by
  have he : Set.range (absoluteRho p) = Set.range (rho p) := by
    ext x
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨restriction p g, rfl⟩
    · rintro ⟨g,rfl⟩
      obtain ⟨u,rfl⟩ := restriction_surjective p g
      exact ⟨u,rfl⟩
  rw [he, Nat.card_range_of_injective (faithful p), galois_card]

def absoluteRotations : Subgroup Absolute := (rotations p).comap (restriction p)

theorem absolute_index : (absoluteRotations p).index = p-1 := by
  rw [absoluteRotations, Subgroup.index_comap_of_surjective _ (restriction_surjective p), index]

def absoluteChi : absoluteRotations p →* ℂ :=
  (chi p).comp ((restriction p).subgroupComap (rotations p))

theorem absoluteChi_continuous : Continuous (absoluteChi p) := by
  have hc : Continuous ((restriction p).subgroupComap (rotations p)) :=
    ((restriction_continuous p).comp continuous_subtype_val).subtype_mk _
  exact (continuous_of_discreteTopology : Continuous (chi p)).comp hc

theorem absoluteChi_order : orderOf (absoluteChi p) = p := by
  apply orderOf_eq_prime
  · ext h
    rw [MonoidHom.pow_apply]
    exact chi_power p _
  · intro hn
    apply chi_nontrivial p
    ext h
    obtain ⟨σ,hσ⟩ := restriction_surjective p h.val
    let s : absoluteRotations p := ⟨σ, show restriction p σ ∈ rotations p from hσ.symm ▸ h.property⟩
    have hs : (restriction p).subgroupComap (rotations p) s = h := Subtype.ext hσ
    rw [← hs]
    exact DFunLike.congr_fun hn s

theorem absolute_induced :
    Nonempty ((ind (absoluteRotations p).subtype (Monomial.line (absoluteChi p))).Equiv
      (absoluteRho p)) := by
  let D := chart p
  let χ := chi p
  exact Monomial.pullback χ (D.model χ) (restriction p) (restriction_surjective p) (D.col χ 1)
    (fun h => by rw [D.model_col, mul_one]; simpa using D.col_right χ 1 h)
    D.r (fun g => (D.cover g).exists) (Pi.basisFun ℂ (Axis p))
    (fun i => by rw [D.model_col, mul_one, D.col_rep])

theorem absolute_irreducible : (absoluteRho p).IsIrreducible := by
  have : Nontrivial (Subrepresentation (absoluteRho p)) := by
    refine ⟨⊥, ⊤, fun h ↦ ?_⟩
    exact (bot_ne_top : (⊥ : Submodule ℂ (Axis p → ℂ)) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  let U : Subrepresentation (rho p) :=
    ⟨W.toSubmodule, fun g _ hv ↦ by
      obtain ⟨u,rfl⟩ := restriction_surjective p g
      exact W.apply_mem_toSubmodule u hv⟩
  have : IsSimpleOrder (Subrepresentation (rho p)) := irreducible p
  rcases eq_bot_or_eq_top U with hu|hu
  · have hh := congrArg Subrepresentation.toSubmodule hu
    exact (hW (Subrepresentation.toSubmodule_injective hh)).elim
  · have hh := congrArg Subrepresentation.toSubmodule hu
    exact Subrepresentation.toSubmodule_injective hh

/-- Genuine finite-image irreducible representations of the absolute Galois
group of ℚ with no upper bound on the dimension. The inducing character is
continuous of prime order p, and the degree is p − 1. -/
theorem unbounded (N : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime), 2 < q ∧ N < Module.finrank ℂ (Axis q → ℂ) ∧
      (absoluteRho q).IsIrreducible ∧ (Set.range (absoluteRho q)).Finite ∧
      (absoluteRotations q).index = q-1 ∧ orderOf (absoluteChi q) = q ∧
      Continuous (absoluteChi q) ∧
      Nonempty ((ind (absoluteRotations q).subtype (Monomial.line (absoluteChi q))).Equiv
        (absoluteRho q)) := by
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (N + 3)
  have : Fact q.Prime := ⟨hq'⟩
  refine ⟨q,this,by omega,?_,absolute_irreducible q,absolute_finite q,absolute_index q,
    absoluteChi_order q,absoluteChi_continuous q,absolute_induced q⟩
  rw [rank]
  omega

end
end Level23.KummerFamily
