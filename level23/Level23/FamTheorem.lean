module
public import Level23.FamNew
public import Level23.FamComparison
public import Level23.FamAdeleRamified
public import Level23.FamConstantFamily

/-! From class field theory to normalized new theta forms, for all odd
parameters. The two analytic continuations are compared with the Mellin
integral. The actual GL₂(𝔸) lift is tested on its unipotent quotient. -/
@[expose] public section
open NumberField MeasureTheory UpperHalfPlane Level23.Adelic
open scoped MatrixGroups
namespace Level23.Artin.CubicFamily
noncomputable section

local instance (m : Parameter) : NeZero (level m) := ⟨(level_pos m).ne'⟩

structure AdelicProperties {m : Parameter} (h : System m) : Prop where
  center : ∃ ω : IdeleClassGroup ℤ ℚ →ₜ* ℂ,
    LevelN.LiftProperties (N := level m) h.form (nebentypus (disc m)) ω ∧
    LevelN.RamifiedProperties (level m) ω
  cuspidal : ∀ (x : Level23.Adelic.G A) (ν : Measure CircleA) [IsFiniteMeasure ν] [ν.IsAddLeftInvariant],
    (∫ z, LevelN.along h.form x z ∂ν) = 0
  whittaker : ∀ (n : ℤ) (x : Level23.Adelic.G A) (b : A),
    LevelN.fourier h.form n (Matrix.GeneralLinearGroup.upperRightHom b * x) = additive n (πA b) * LevelN.fourier h.form n x
  generic : ∀ z : ℍ, LevelN.fourier h.form 1 (join (z.toSL2R : Level23.Adelic.G ℝ) 1) ≠ 0
  coefficients : ∀ n : ℕ, (fourier m (disc m) n : ℂ) =
    (Real.sqrt (n:ℝ) : ℂ) * LevelN.coeff h.form n
  uniform : ∀ n : ℤ, 3 * ‖LevelN.coeff h.form n‖ ^ 2 ≤ 4
  sharp : ∀ n : ℕ, 0 < n → (3 * ‖LevelN.coeff h.form n‖ ^ 2 = 4 ↔ n = 3 ∧ 3 ∣ m.val)

theorem System.adelic {m : Parameter} (h : System m) : AdelicProperties h := by
  obtain ⟨_,he,hs⟩ := normalized_discr m
  have hχ : LevelN.HasCharacter (N := level m) h.form (nebentypus (disc m)) :=
    h.eigenform.weight.2
  have ho : Odd (level m) := by
    have hc : level m % 8 = 7 := level_mod_eight m he
    exact Nat.odd_iff.mpr (by omega)
  exact ⟨⟨_,LevelN.properties h.nonzero hχ h.arithmetic.quadratic.2.1,
      LevelN.ramified h.nonzero hχ (nebentypus_int (negative_factor m he))
        (Int.squarefree_natAbs.mpr hs) ho⟩,
    LevelN.constant_term h.form,LevelN.fourier_equivariant h.form,h.whittaker_nonzero,
    h.whittaker_coeff,h.whittaker_bound,fun _ hn => h.whittaker_bound_eq hn⟩

structure ThetaReciprocity (m : Parameter) : Prop where
  system : System m
  classical : Eigenform m
  new_at_conductor : formFun m ∉ oldSpace (level m)
  comparison : Comparison m
  adelic : AdelicProperties system
  estimate : ∀ n : ℕ, 3 * fourier m (disc m) n ^ 2 ≤ 4 * (n:ℤ)
  equality : ∀ n : ℕ, 0 < n → (3 * fourier m (disc m) n ^ 2 = 4 * (n:ℤ) ↔ n = 3 ∧ 3 ∣ m.val)
  exceptions : ∀ n : ℕ, ((n:ℤ) < fourier m (disc m) n ^ 2 ↔ (n = 3 ∨ n = 15) ∧ n ∣ m.val)

theorem System.reciprocity {m : Parameter} (h : System m) : ThetaReciprocity m := by
  obtain ⟨_,he,_⟩ := normalized_discr m
  exact ⟨h,h.eigenform,h.newness,h.comparison,h.adelic,square_sharp m _,
    fun _ hn => square_sharp_of_discr m _ he hn,square_exceptions_of_discr m _ he⟩

def InfiniteFamily : Prop :=
  ∃ f : ℕ → Parameter, StrictMono (fun i => level (f i)) ∧
    LinearIndependent ℂ (fun i => formFun (f i)) ∧
    (∀ i, ThetaReciprocity (f i)) ∧
    ∀ i j, i ≠ j →
      ¬ Nonempty (Geom.F (f i) ≃ₐ[ℚ] Geom.F (f j)) ∧
      ¬ Nonempty (E (f i) ≃ₐ[ℚ] E (f j)) ∧
      ¬ Nonempty (L (f i) ≃ₐ[ℚ] L (f j)) ∧
      (∃ p : ℕ, p.Prime ∧ fourier (f i) (disc (f i)) p ≠ fourier (f j) (disc (f j)) p) ∧
      formFun (f i) ≠ formFun (f j)

theorem infinite_of_systems (h : ∀ m : Parameter, System m) : InfiniteFamily := by
  obtain ⟨f,hm,hd⟩ := distinct_systems
  exact ⟨f,hm,forms_linearIndependent f (fun _ => h _) hm.injective,
    fun _ => (h _).reciprocity,hd⟩

end
end Level23.Artin.CubicFamily
