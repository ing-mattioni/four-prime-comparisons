module
public import Level23.UniData
public import Level23.FamConstant
public import Level23.AutomorphicOrbit

/-!
The orbit span in the right regular representation on adelic functions.
All vectors are continuous, bounded, invariant on the left by GL₂(ℚ),
have the same central character and vanish under constant term integration.
-/
@[expose] public section

open NumberField Matrix.GeneralLinearGroup MeasureTheory UpperHalfPlane
namespace Level23.Adelic.Uniform
noncomputable section

abbrev regular := Automorphic.regular

variable (D : Datum)

abbrev space := Cyclic.space regular D.lift
abbrev action : Representation ℂ (G A) (space D) := Cyclic.action regular D.lift
abbrev generator : (space D) := Cyclic.gen regular D.lift

theorem translate (g : G A) (f : (space D)) (x : G A) :
    ((action D) g f).val x = f.val (x * g) := rfl

theorem generator_ne_zero : (generator D) ≠ 0 :=
  fun h => D.props.nonzero (congrArg Subtype.val h)

theorem continuous (f : (space D)) : Continuous f.val := by
  apply Cyclic.orbit_induction regular D.lift (P := Continuous) _ _ _ _ f
  · intro g
    exact D.props.continuous.comp (continuous_id.mul continuous_const)
  · exact continuous_const
  · exact fun _ _ hf hh => hf.add hh
  · exact fun a _ hf => continuous_const.smul hf

theorem bound (f : (space D)) : ∃ C : ℝ, ∀ x : G A, ‖f.val x‖ ≤ C := by
  apply Cyclic.orbit_induction regular D.lift (P := fun h => ∃ C : ℝ, ∀ x, ‖h x‖ ≤ C) _ _ _ _ f
  · intro g
    obtain ⟨C,hC⟩ := D.props.bounded
    exact ⟨C,fun x => hC (x*g)⟩
  · exact ⟨0,fun _ => (norm_zero (E := ℂ)).le⟩
  · rintro a b ⟨C,hC⟩ ⟨D₀,hD⟩
    exact ⟨C+D₀,fun x => (norm_add_le (a x) (b x)).trans (add_le_add (hC x) (hD x))⟩
  · rintro a b ⟨C,hC⟩
    refine ⟨‖a‖ * C,fun x => ?_⟩
    rw [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

theorem rational (f : (space D)) (r : G ℚ) (x : G A) :
    f.val (diagonal r * x) = f.val x := by
  apply Cyclic.orbit_induction regular D.lift (P := fun h => h (diagonal r * x) = h x) _ _ _ _ f
  · intro g
    change D.lift (diagonal r * x * g) = D.lift (x * g)
    rw [mul_assoc]
    exact D.props.left _ _
  · rfl
  · exact fun _ _ ha hb => congrArg₂ (· + ·) ha hb
  · exact fun a _ hb => congrArg (a • ·) hb

theorem central_character (f : (space D)) (u : Aˣ) : (action D) (scalar2 u) f = D.ω (QuotientGroup.mk u) • f := by
  apply Subtype.ext
  funext x
  change f.val (x * scalar2 u) = D.ω (QuotientGroup.mk u) * f.val x
  apply Cyclic.orbit_induction regular D.lift
    (P := fun h => h (x * scalar2 u) = D.ω (QuotientGroup.mk u) * h x) _ _ _ _ f
  · intro g
    change D.lift (x * scalar2 u * g) = D.ω (QuotientGroup.mk u) * D.lift (x*g)
    rw [mul_assoc,scalar2,scalar_commute,← mul_assoc]
    exact D.props.action u _
  · exact (mul_zero _).symm
  · intro a b ha hb
    simp only [Pi.add_apply,ha,hb,mul_add]
  · intro a b hb
    simp only [Pi.smul_apply,smul_eq_mul,hb,mul_left_comm]

theorem fixed (k : G A) (ha : arch k = 1) (hk : finitePart k ∈ LevelN.K1 D.N) :
    (action D) k (generator D) = (generator D) :=
  Subtype.ext (funext fun x => D.props.right x k ha hk)

theorem weight_one (k : G ℝ) (hp : 0 < k.det.val) (hk : k • I = I) :
    (action D) (join k 1) (generator D) =
      ((Real.sqrt k.det.val : ℂ) / denom k I) • (generator D) :=
  Subtype.ext (funext fun x => D.props.rotation x k hp hk)

abbrev period := Automorphic.period

theorem period_translate (x g : G A) : period x (regular g D.lift) = LevelN.along D.form (x * g) := by
  funext z
  change D.lift (upperRightHom (Quotient.out z) * x * g) = _
  rw [mul_assoc]
  exact congrArg (LevelN.along D.form (x*g)) (Quotient.out_eq z)

theorem period_eval (f : (space D)) (x : G A) (a : A) :
    period x f.val (πA a) = f.val (upperRightHom a * x) := by
  apply Cyclic.orbit_induction regular D.lift
    (P := fun h => period x h (πA a) = h (upperRightHom a * x)) _ _ _ _ f
  · intro g
    rw [period_translate D]
    exact congrArg D.lift (mul_assoc (upperRightHom a) x g).symm
  · rfl
  · intro b c hb hc
    rw [map_add,Pi.add_apply,hb,hc,Pi.add_apply]
  · intro a b hb
    rw [map_smul,Pi.smul_apply,hb,Pi.smul_apply]

theorem period_continuous (f : (space D)) (x : G A) : Continuous (period x f.val) := by
  apply (QuotientAddGroup.isQuotientMap_mk principal).continuous_iff.mpr
  change Continuous (fun a : A => period x f.val (πA a))
  simp_rw [period_eval D]
  exact (continuous D f).comp (continuous_upperRightHom.mul continuous_const)

theorem zero_constant_term (f : (space D)) (x : G A) (ν : Measure CircleA) [IsFiniteMeasure ν]
    [ν.IsAddLeftInvariant] : (∫ z, period x f.val z ∂ν) = 0 := by
  suffices Continuous (period x f.val) ∧ (∫ z, period x f.val z ∂ν) = 0 from this.2
  apply Cyclic.orbit_induction regular D.lift
    (P := fun h => Continuous (period x h) ∧ (∫ z, period x h z ∂ν) = 0) _ _ _ _ f
  · intro g
    rw [period_translate D]
    exact ⟨LevelN.along_cont D.form _,LevelN.constant_term D.form _ ν⟩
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

theorem cusp (f : (space D)) (x : G A) : (∫ z, period x f.val z ∂μ) = 0 := by
  unfold μ
  exact zero_constant_term D f x _

end
end Level23.Adelic.Uniform
