module
public import Level23.AutomorphicCyclic
public import Level23.AdelicCuspidal
public import Level23.AdelicCenter
public import Mathlib.RepresentationTheory.Tannaka

/-!
The orbit span in the right regular representation on adelic functions.
All vectors are continuous, bounded, invariant on the left by GL₂(ℚ),
have the same central character and vanish under constant term integration.
-/
@[expose] public section

open NumberField Matrix.GeneralLinearGroup MeasureTheory UpperHalfPlane
namespace Level23.Adelic.Automorphic
noncomputable section

/-- The right regular action, with (R(g)f)(x) = f(xg). -/
abbrev regular : Representation ℂ (G A) (G A → ℂ) :=
  TannakaDuality.FiniteGroup.rightRegular

abbrev space := Cyclic.space regular lift
abbrev action : Representation ℂ (G A) space := Cyclic.action regular lift
abbrev generator : space := Cyclic.gen regular lift

theorem translate (g : G A) (f : space) (x : G A) :
    (action g f).val x = f.val (x * g) := rfl

theorem generator_ne_zero : generator ≠ 0 :=
  fun h => nonzero (congrArg Subtype.val h)

theorem continuous (f : space) : Continuous f.val := by
  apply Cyclic.orbit_induction regular lift (P := Continuous) _ _ _ _ f
  · intro g
    exact lift_continuous.comp (continuous_id.mul continuous_const)
  · exact continuous_const
  · exact fun _ _ hf hh => hf.add hh
  · exact fun a _ hf => continuous_const.smul hf

theorem bound (f : space) : ∃ C : ℝ, ∀ x : G A, ‖f.val x‖ ≤ C := by
  apply Cyclic.orbit_induction regular lift (P := fun h => ∃ C : ℝ, ∀ x, ‖h x‖ ≤ C) _ _ _ _ f
  · intro g
    obtain ⟨C,hC⟩ := bounded
    exact ⟨C,fun x => hC (x*g)⟩
  · exact ⟨0,fun _ => (norm_zero (E := ℂ)).le⟩
  · rintro a b ⟨C,hC⟩ ⟨D,hD⟩
    exact ⟨C+D,fun x => (norm_add_le (a x) (b x)).trans (add_le_add (hC x) (hD x))⟩
  · rintro a b ⟨C,hC⟩
    refine ⟨‖a‖ * C,fun x => ?_⟩
    rw [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

theorem rational (f : space) (r : G ℚ) (x : G A) :
    f.val (diagonal r * x) = f.val x := by
  apply Cyclic.orbit_induction regular lift (P := fun h => h (diagonal r * x) = h x) _ _ _ _ f
  · intro g
    change lift (diagonal r * x * g) = lift (x * g)
    rw [mul_assoc,left]
  · rfl
  · exact fun _ _ ha hb => congrArg₂ (· + ·) ha hb
  · exact fun a _ hb => congrArg (a • ·) hb

theorem central_character (f : space) (u : Aˣ) : action (scalar2 u) f = central u • f := by
  apply Subtype.ext
  funext x
  change f.val (x * scalar2 u) = central u * f.val x
  apply Cyclic.orbit_induction regular lift
    (P := fun h => h (x * scalar2 u) = central u * h x) _ _ _ _ f
  · intro g
    change lift (x * scalar2 u * g) = central u * lift (x*g)
    rw [mul_assoc,scalar2,scalar_commute,← mul_assoc,← central_action]
  · exact (mul_zero _).symm
  · intro a b ha hb
    simp only [Pi.add_apply,ha,hb,mul_add]
  · intro a b hb
    simp only [Pi.smul_apply,smul_eq_mul,hb,mul_left_comm]

theorem fixed (k : G A) (ha : arch k = 1) (hk : finitePart k ∈ K1) :
    action k generator = generator :=
  Subtype.ext (funext fun x => right x k ha hk)

theorem weight_one (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
    action (join k 1) generator =
      ((Real.sqrt k.det.val : ℂ) / denom k I) • generator :=
  Subtype.ext (funext fun x => rotation x k hp hk)

/-- Evaluation along the additive adelic quotient. On the cyclic subspace,
the value is independent of the representative by `period_eval`. -/
def period (x : G A) : (G A → ℂ) →ₗ[ℂ] (CircleA → ℂ) where
  toFun f z := f (upperRightHom (Quotient.out z) * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem period_translate (x g : G A) : period x (regular g lift) = along (x * g) := by
  funext z
  change lift (upperRightHom (Quotient.out z) * x * g) = _
  rw [mul_assoc]
  exact congrArg (along (x*g)) (Quotient.out_eq z)

theorem period_eval (f : space) (x : G A) (a : A) :
    period x f.val (πA a) = f.val (upperRightHom a * x) := by
  apply Cyclic.orbit_induction regular lift
    (P := fun h => period x h (πA a) = h (upperRightHom a * x)) _ _ _ _ f
  · intro g
    rw [period_translate]
    exact congrArg lift (mul_assoc (upperRightHom a) x g).symm
  · rfl
  · intro b c hb hc
    rw [map_add,Pi.add_apply,hb,hc,Pi.add_apply]
  · intro a b hb
    rw [map_smul,Pi.smul_apply,hb,Pi.smul_apply]

theorem period_continuous (f : space) (x : G A) : Continuous (period x f.val) := by
  apply (QuotientAddGroup.isQuotientMap_mk principal).continuous_iff.mpr
  change Continuous (fun a : A => period x f.val (πA a))
  simp_rw [period_eval]
  exact (continuous f).comp (continuous_upperRightHom.mul continuous_const)

theorem zero_constant_term (f : space) (x : G A) (ν : Measure CircleA) [IsFiniteMeasure ν]
    [ν.IsAddLeftInvariant] : (∫ z, period x f.val z ∂ν) = 0 := by
  suffices Continuous (period x f.val) ∧ (∫ z, period x f.val z ∂ν) = 0 from this.2
  apply Cyclic.orbit_induction regular lift
    (P := fun h => Continuous (period x h) ∧ (∫ z, period x h z ∂ν) = 0) _ _ _ _ f
  · intro g
    rw [period_translate]
    exact ⟨along_cont _,constant_term _ ν⟩
  · rw [map_zero]
    exact ⟨continuous_const,integral_zero _ _⟩
  · rintro a b ⟨ha,h1⟩ ⟨hb,h2⟩
    rw [map_add]
    refine ⟨ha.add hb,?_⟩
    simp_rw [Pi.add_apply]
    rw [integral_add (ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),h1,h2,zero_add]
  · rintro c a ⟨ha,h1⟩
    rw [map_smul]
    refine ⟨continuous_const.smul ha,?_⟩
    simp_rw [Pi.smul_apply]
    rw [integral_smul,h1,smul_zero]

theorem cusp (f : space) (x : G A) : (∫ z, period x f.val z ∂μ) = 0 := by
  unfold μ
  exact zero_constant_term f x _

end
end Level23.Adelic.Automorphic
