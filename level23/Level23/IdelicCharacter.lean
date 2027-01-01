module
public import Level23.IdelicClass
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Analysis.Complex.Basic

/-!
# Unramified unitary characters from ideal classes

The unramified condition here means triviality on the full product of
local unit groups at the finite places and on the entire infinite part.
This is the ordinary ideal class group, with no narrow condition.
-/
@[expose] public section
open IsDedekindDomain NumberField HeightOneSpectrum
open scoped nonZeroDivisors AdeleRing Classical
namespace Level23.Idelic
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

def liftCharacter : (ClassGroup (𝓞 K) →* ℂ) →* (Ideles K →ₜ* ℂ) where
  toFun ψ := ⟨ψ.comp (toClass K), continuous_toClass K ψ⟩
  map_one' := ContinuousMonoidHom.ext fun _ => rfl
  map_mul' _ _ := ContinuousMonoidHom.ext fun _ => rfl

theorem liftCharacter_apply (ψ : ClassGroup (𝓞 K) →* ℂ) (x : Ideles K) :
    liftCharacter K ψ x = ψ (toClass K x) := rfl

theorem liftCharacter_injective : Function.Injective (liftCharacter K) := by
  intro ψ φ he
  apply MonoidHom.ext
  intro c
  obtain ⟨x, rfl⟩ := toClass_surjective K c
  exact DFunLike.congr_fun he x

theorem orderOf_liftCharacter (ψ : ClassGroup (𝓞 K) →* ℂ) :
    orderOf (liftCharacter K ψ) = orderOf ψ :=
  orderOf_injective _ (liftCharacter_injective K) ψ

theorem exists_character (ψ : ClassGroup (𝓞 K) →* ℂ) {n : ℕ} (h : orderOf ψ = n) :
    ∃ χ : Ideles K →ₜ* ℂ, orderOf χ = n ∧ ∀ x, χ x = ψ (toClass K x) :=
  ⟨liftCharacter K ψ, (orderOf_liftCharacter K ψ).trans h, liftCharacter_apply K ψ⟩

def classCharacter : (ClassGroup (𝓞 K) →* ℂ) →* (C K →ₜ* ℂ) where
  toFun ψ := ⟨ψ.comp (classMap K), continuous_classMap K ψ⟩
  map_one' := ContinuousMonoidHom.ext fun _ => rfl
  map_mul' _ _ := ContinuousMonoidHom.ext fun _ => rfl

theorem classCharacter_apply (ψ : ClassGroup (𝓞 K) →* ℂ) (x : C K) :
    classCharacter K ψ x = ψ (classMap K x) := rfl

theorem classCharacter_mk (ψ : ClassGroup (𝓞 K) →* ℂ) (x : Ideles K) :
    classCharacter K ψ (QuotientGroup.mk x) = liftCharacter K ψ x := rfl

theorem classCharacter_injective : Function.Injective (classCharacter K) := by
  intro ψ φ he
  apply MonoidHom.ext
  intro c
  obtain ⟨x, rfl⟩ := classMap_surjective K c
  exact DFunLike.congr_fun he x

theorem orderOf_classCharacter (ψ : ClassGroup (𝓞 K) →* ℂ) :
    orderOf (classCharacter K ψ) = orderOf ψ :=
  orderOf_injective _ (classCharacter_injective K) ψ

theorem norm_classCharacter (ψ : ClassGroup (𝓞 K) →* ℂ) (x : C K) :
    ‖classCharacter K ψ x‖ = 1 := by
  exact (ψ.isOfFinOrder (isOfFinOrder_of_finite (classMap K x))).norm_eq_one

theorem norm_liftCharacter (ψ : ClassGroup (𝓞 K) →* ℂ) (x : Ideles K) :
    ‖liftCharacter K ψ x‖ = 1 := norm_classCharacter K ψ (QuotientGroup.mk x)

theorem liftCharacter_principal (ψ : ClassGroup (𝓞 K) →* ℂ) (x : Kˣ) :
    liftCharacter K ψ (IdeleGroup.unitEmbedding (𝓞 K) K x) = 1 := by
  rw [liftCharacter_apply, toClass_principal, map_one]

theorem classCharacter_infinite (ψ : ClassGroup (𝓞 K) →* ℂ)
    (v : InfinitePlace K) (x : v.Completionˣ) :
    classCharacter K ψ (IdeleClassGroup.ofCompletion (𝓞 K) K v x) = 1 := by
  rw [classCharacter_apply, classMap_infinite, map_one]

theorem classCharacter_uniformizer (ψ : ClassGroup (𝓞 K) →* ℂ)
    (v : Place K) (x : (v.adicCompletion K)ˣ)
    (hx : Valued.v x.val = WithZero.exp (-1 : ℤ)) :
    classCharacter K ψ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x) =
      ψ (ClassGroup.mk0 (prime K v)) := by
  rw [classCharacter_apply, classMap_uniformizer K v x hx]

def Unramified (χ : C K →ₜ* ℂ) : Prop :=
  ∀ x : Ideles K, (∀ v : Place K, Valued.v (x.val.2 v) = 1) → χ (QuotientGroup.mk x) = 1

theorem unramified (ψ : ClassGroup (𝓞 K) →* ℂ) : Unramified K (classCharacter K ψ) := by
  intro x hx
  rw [classCharacter_apply, classMap_mk, toClass_units K x hx, map_one]

theorem toIdeal_eq_one_iff (x : Ideles K) :
    toIdeal K x = 1 ↔ ∀ v : Place K, Valued.v (x.val.2 v) = 1 := by
  refine ⟨fun h v => ?_,toIdeal_units K x⟩
  have hn := (Valuation.ne_zero_iff Valued.v).mpr (ne_zero K x v)
  have he := count_toIdeal K x v
  rw [h, Units.val_one, FractionalIdeal.count_one, ord] at he
  rw [← WithZero.exp_log hn, neg_eq_zero.mp he.symm, WithZero.exp_zero]

theorem classMap_eq_one_iff (c : C K) :
    classMap K c = 1 ↔ ∃ x : Ideles K, QuotientGroup.mk x = c ∧
      ∀ v : Place K, Valued.v (x.val.2 v) = 1 := by
  constructor
  · obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective c
    rw [classMap_mk, toClass, MonoidHom.comp_apply, ClassGroup.mk_eq_one_iff,
      FractionalIdeal.isPrincipal_iff]
    rintro ⟨a,ha⟩
    have han : a ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mp
      (ha.symm.trans_ne (toIdeal K x).ne_zero)
    let y := IdeleGroup.unitEmbedding (𝓞 K) K (Units.mk0 a han)
    have hy : (QuotientGroup.mk y : C K) = 1 := (QuotientGroup.eq_one_iff y).mpr ⟨Units.mk0 a han,rfl⟩
    have hh : toIdeal K x = toIdeal K y := Units.ext (ha.trans
      (toIdeal_principal K (Units.mk0 a han)).symm)
    exact ⟨x / y, by rw [QuotientGroup.mk_div, hy, div_one],
      (toIdeal_eq_one_iff K _).mp (by rw [map_div, hh, div_self'])⟩
  · rintro ⟨x,rfl,hx⟩
    exact toClass_units K x hx

theorem eq_on_fibers {χ : C K →ₜ* ℂ} (hχ : Unramified K χ)
    {x y : C K} (h : classMap K x = classMap K y) : χ x = χ y := by
  have hm : classMap K (x / y) = 1 := by rw [map_div, h, div_self']
  obtain ⟨u,hu,hu'⟩ := (classMap_eq_one_iff K _).mp hm
  have hr := hχ u hu'
  rw [hu] at hr
  conv_lhs => rw [← div_mul_cancel x y, map_mul, hr, one_mul]

theorem exists_classCharacter {χ : C K →ₜ* ℂ} (hχ : Unramified K χ) :
    ∃ ψ : ClassGroup (𝓞 K) →* ℂ, classCharacter K ψ = χ := by
  choose r hr using classMap_surjective K
  let ψ : ClassGroup (𝓞 K) →* ℂ :=
    { toFun := fun c => χ (r c)
      map_one' := (eq_on_fibers K hχ ((hr 1).trans (map_one (classMap K)).symm)).trans (map_one χ)
      map_mul' := fun c d =>
        (eq_on_fibers K hχ (show classMap K (r (c*d)) = classMap K (r c * r d) by
          rw [map_mul, hr, hr, hr])).trans (map_mul χ _ _) }
  exact ⟨ψ, ContinuousMonoidHom.ext fun x => eq_on_fibers K hχ (hr (classMap K x))⟩

/-- All unramified characters trivial at infinity arise from ideal classes. -/
def unramifiedEquiv : (ClassGroup (𝓞 K) →* ℂ) ≃ {χ : C K →ₜ* ℂ // Unramified K χ} :=
  Equiv.ofBijective (fun ψ => ⟨classCharacter K ψ, unramified K ψ⟩)
    ⟨fun _ _ h => classCharacter_injective K (congrArg Subtype.val h), by
      rintro ⟨χ,hχ⟩
      obtain ⟨ψ,rfl⟩ := exists_classCharacter K hχ
      exact ⟨ψ,rfl⟩⟩

end
end Level23.Idelic
