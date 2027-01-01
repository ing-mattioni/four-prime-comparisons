module
public import Level23.UniSimple
public import Level23.UniPSSmooth
public import Level23.UnitaryRestrictedTotal
public import Level23.UnitaryGramLift
public import Level23.UnitaryElementary

/-!
The restricted Hilbert tensor of the Hardy model and the local principal
series. An arbitrary choice of admissible parameters at each place is
allowed. Its elementary tensors admit arbitrary vectors in finitely many
slots, with the normalized newvector elsewhere.
-/
@[expose] public section
open UpperHalfPlane
open scoped Classical
namespace Level23.Adelic.Uniform.Tensor
noncomputable section
open Automorphic (infinityAction real_matrix_coefficient infinityCoeff)
open Automorphic.Form (Hardy Sz)

def realVector (g : G ℝ) : Hardy := infinityAction g (Sz (false,I))

variable (D : Datum) (P : ∀ v, @Param v (D.spec v))

abbrev Local (v : Place) := @Param.H v (D.spec v) (P v)
abbrev localAction (v : Place) := @Param.π v (D.spec v) (P v)
def base (v : Place) : Local D P v := @Param.unit v (D.spec v) (P v)
def primeVector (v : Place) (g : G (localRing v)) : Local D P v :=
  localAction D P v g (base D P v)

theorem base_unit (v : Place) : inner ℂ (base D P v) (base D P v) = 1 := by
  let _ := D.spec v
  rw [inner_self_eq_norm_sq_to_K,base,(P v).norm_unit]
  simp

theorem prime_one (v : Place) : primeVector D P v 1 = base D P v := by
  rw [primeVector,map_one]
  rfl

theorem restricted (g : G A) :
    ∀ᶠ v in Filter.cofinite, primeVector D P v (atP v (finitePart g)) = base D P v := by
  filter_upwards [D.regular (finitePart g)] with v hv
  exact @Param.act_level v (D.spec v) (P v) _ hv

private theorem orbit_inner {Γ E : Type} [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (e : E) (g h : Γ) :
    inner ℂ (π g e) (π h e) = inner ℂ e (π (g⁻¹*h) e) := by
  rw [← (π g).inner_map_map e (π (g⁻¹*h) e)]
  change _ = inner ℂ _ ((π g * π (g⁻¹*h)) e)
  rw [← map_mul,mul_inv_cancel_left]

theorem real_inner (g h : G ℝ) :
    inner ℂ (realVector g) (realVector h) = infinityCoeff (g⁻¹*h) :=
  (orbit_inner infinityAction (Sz (false,I)) g h).trans (real_matrix_coefficient _)

theorem prime_inner (v : Place) (g h : G (localRing v)) :
    inner ℂ (primeVector D P v g) (primeVector D P v h) = D.localCoeff v (g⁻¹*h) := by
  let _ := D.spec v
  refine (orbit_inner (localAction D P v) (base D P v) g h).trans ?_
  exact (P v).spherical.unique (D.parameter v).spherical
    ((P v).coeff_one.trans (D.parameter v).coeff_one.symm) _

abbrev Tuple := Restricted.Tuple Hardy (base D P)
abbrev fullKernel := Restricted.kernel (R := Hardy) (u := base D P) (base_unit D P)
abbrev Full := (fullKernel D P).Space

def pure (x : Tuple D P) : Full D P := (fullKernel D P).generator x

theorem pure_inner (x y : Tuple D P) :
    inner ℂ (pure D P x) (pure D P y) = inner ℂ x.1 y.1 *
      ∏' v, inner ℂ (x.2.val v) (y.2.val v) :=
  (fullKernel D P).inner_generator x y

def translated (g : G A) : Tuple D P :=
  (realVector (arch g),⟨fun v => primeVector D P v (atP v (finitePart g)),restricted D P g⟩)

theorem gram_formula (g h : G A) :
    inner ℂ (pure D P (translated D P g)) (pure D P (translated D P h)) =
      inner ℂ ((petersson D).π g (petersson D).pure)
        ((petersson D).π h (petersson D).pure) := by
  rw [pure_inner,orbit_inner,(petersson D).global_coefficient (weak_holomorphic D),Datum.product]
  simp only [translated,real_inner,prime_inner,map_mul,map_inv]

theorem realize (g : G ℝ) (f : ∀ v, G (localRing v))
    (hf : ∀ᶠ v in Filter.cofinite, primeVector D P v (f v) = base D P v) :
    ∃ x : G A, arch x = g ∧ ∀ v,
      primeVector D P v (atP v (finitePart x)) = primeVector D P v (f v) := by
  have hs : {v | primeVector D P v (f v) ≠ base D P v}.Finite := hf
  let s := hs.toFinset
  refine ⟨join g (s.toList.map fun w => singleP w (f w)).prod,arch_join _ _,?_⟩
  intro v
  rw [finite_join,Automorphic.Tensor.atP_tuple f s.toList s.nodup_toList v]
  split
  · rfl
  · rename_i hv
    rw [prime_one]
    symm
    simpa [s] using hv

theorem real_total : Restricted.Total (Set.range realVector) := by
  intro V hV hv
  exact hardy_total V hV fun g => hv (Set.mem_range_self g)

theorem prime_total (v : Place) : Restricted.Total (Set.range (primeVector D P v)) := by
  intro V hV hv
  exact @Param.total v (D.spec v) (P v) V hV fun g => hv (Set.mem_range_self g)

theorem translated_total (W : Submodule ℂ (Full D P)) (hc : IsClosed (W : Set (Full D P)))
    (hw : ∀ g, pure D P (translated D P g) ∈ W) : W = ⊤ := by
  refine Restricted.total (R := Hardy) (u := base D P) (base_unit D P)
    (p := fun v => Set.range (primeVector D P v))
    real_total (prime_total D P) (fun v => ⟨1,prime_one D P v⟩) W hc ?_
  intro x hx hy
  obtain ⟨g,hg⟩ := hx
  choose f hf using hy
  have he : ∀ᶠ v in Filter.cofinite, primeVector D P v (f v) = base D P v := by
    filter_upwards [x.2.property] with v hv
    exact (hf v).trans hv
  obtain ⟨a,ha,hb⟩ := realize D P g f he
  have hax : translated D P a = x := by
    refine Prod.ext ?_ (Subtype.ext (funext fun v => (hb v).trans (hf v)))
    change realVector (arch a) = _
    rw [ha,hg]
  rw [← hax]
  exact hw a

/-- Componentwise translation of every restricted tuple. -/
def move (g : G A) (x : Tuple D P) : Tuple D P :=
  (infinityAction (arch g) x.1,
    ⟨fun v => localAction D P v (atP v (finitePart g)) (x.2.val v),by
      filter_upwards [x.2.property,restricted D P g] with v hv h
      rw [hv]
      exact h⟩)

theorem move_inner (g : G A) (x y : Tuple D P) :
    (fullKernel D P).K (move D P g x) (move D P g y) = (fullKernel D P).K x y := by
  change Restricted.k (move D P g x) (move D P g y) = Restricted.k x y
  simp only [Restricted.k,move,LinearIsometryEquiv.inner_map_map]

theorem move_one (x : Tuple D P) : move D P 1 x = x := by
  refine Prod.ext ?_ (Subtype.ext (funext fun v => ?_))
  · simp [move]
  · simp [move]

theorem move_mul (g h : G A) (x : Tuple D P) :
    move D P (g*h) x = move D P g (move D P h x) := by
  refine Prod.ext ?_ (Subtype.ext (funext fun v => ?_))
  · simp only [move,map_mul]
    rfl
  · simp only [move,map_mul]
    rfl

theorem move_translated (g h : G A) :
    move D P g (translated D P h) = translated D P (g*h) := by
  refine Prod.ext ?_ (Subtype.ext (funext fun v => ?_))
  · simp only [move,translated,realVector,map_mul]
    rfl
  · simp only [move,translated,primeVector,map_mul]
    rfl

def reference : Tuple D P :=
  (Sz (false,I),⟨base D P,Filter.Eventually.of_forall fun _ => rfl⟩)

theorem translated_one : translated D P 1 = reference D P := by
  refine Prod.ext ?_ (Subtype.ext (funext fun v => ?_))
  · simp [translated,realVector,reference]
  · simp [translated,prime_one,reference]

def operator (g : G A) : Full D P →ₗᵢ[ℂ] Full D P :=
  (fullKernel D P).lift (move D P g) (move_inner D P g)

theorem operator_pure (g : G A) (x : Tuple D P) :
    operator D P g (pure D P x) = pure D P (move D P g x) :=
  (fullKernel D P).lift_apply _ _ _

theorem operator_one : operator D P 1 = LinearIsometry.id := by
  refine (fullKernel D P).lift_unique _ _ fun x => ?_
  change operator D P 1 (pure D P x) = pure D P x
  rw [operator_pure,move_one]

theorem operator_mul (g h : G A) :
    operator D P (g*h) = (operator D P g).comp (operator D P h) := by
  refine (fullKernel D P).lift_unique _ _ fun x => ?_
  change operator D P (g*h) (pure D P x) = operator D P g (operator D P h (pure D P x))
  rw [operator_pure,operator_pure,operator_pure,move_mul]

theorem operator_onto (g : G A) : Function.Surjective (operator D P g) := by
  intro x
  refine ⟨operator D P g⁻¹ x,?_⟩
  change ((operator D P g).comp (operator D P g⁻¹)) x = x
  rw [← operator_mul,mul_inv_cancel,operator_one]
  rfl

/-- The componentwise unitary representation constructed before any
identification with the Petersson space. -/
def action : G A →* (Full D P ≃ₗᵢ[ℂ] Full D P) where
  toFun g := LinearIsometryEquiv.ofSurjective (operator D P g) (operator_onto D P g)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    exact DFunLike.congr_fun (operator_one D P) x
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    exact DFunLike.congr_fun (operator_mul D P g h) x

theorem action_pure (g : G A) (x : Tuple D P) :
    action D P g (pure D P x) = pure D P (move D P g x) :=
  operator_pure D P g x

theorem action_reference (g : G A) :
    action D P g (pure D P (reference D P)) = pure D P (translated D P g) := by
  rw [action_pure,← translated_one,move_translated,mul_one]

/-- Canonical unitarity, with the normalization fixed on the newvector. -/
theorem unique_decomposition :
    ∃! U : Full D P ≃ₗᵢ[ℂ] (petersson D).H,
      U (pure D P (reference D P)) = (petersson D).pure ∧
      ∀ g x, U (action D P g x) = (petersson D).π g (U x) := by
  apply Gram.cyclic_equivalence
  · intro W hc hw
    refine translated_total D P W hc ?_
    intro g
    rw [← action_reference]
    exact hw g
  · intro W hc hw
    refine (petersson D).cyclic W hc ?_
    intro g
    rw [← (petersson D).recover_vector,map_smul]
    exact W.smul_mem _ (hw g)
  · intro g
    rw [action_reference,← translated_one,gram_formula,map_one]
    rfl

def decomposition : Full D P ≃ₗᵢ[ℂ] (petersson D).H :=
  (unique_decomposition D P).choose

theorem decomposition_reference :
    decomposition D P (pure D P (reference D P)) = (petersson D).pure :=
  (unique_decomposition D P).choose_spec.1.1

theorem intertwines (g : G A) (x : Full D P) :
    decomposition D P (action D P g x) = (petersson D).π g (decomposition D P x) :=
  (unique_decomposition D P).choose_spec.1.2 g x

theorem decomposition_translated (g : G A) :
    decomposition D P (pure D P (translated D P g)) = (petersson D).π g (petersson D).pure := by
  rw [← action_reference,intertwines,decomposition_reference]

theorem decomposition_pure (g : G A) (x : Tuple D P) :
    decomposition D P (pure D P (move D P g x)) =
      (petersson D).π g (decomposition D P (pure D P x)) := by
  rw [← action_pure,intertwines]

theorem action_continuous : Continuous (fun p : G A × Full D P => action D P p.1 p.2) := by
  apply (decomposition D P).isometry.isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def,intertwines]
  have h := (petersson D).joint.comp
    (continuous_fst.prodMk ((decomposition D P).continuous.comp continuous_snd) :
      Continuous (fun p : G A × Full D P => (p.1,decomposition D P p.2)))
  exact h

theorem action_irreducible (W : Submodule ℂ (Full D P)) (hc : IsClosed (W : Set (Full D P)))
    (hw : ∀ g, ∀ x ∈ W, action D P g x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let T := (decomposition D P).toLinearEquiv.toLinearMap
  have hc' : IsClosed (W.map T : Set (petersson D).H) :=
    (decomposition D P).isometry.isClosedEmbedding.isClosedMap _ hc
  have hs : (petersson D).Invariant (W.map T) := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨action D P g x,hw g x hx,intertwines D P g x⟩
  have hi := Submodule.map_injective_of_injective (f := T) (decomposition D P).injective
  rcases irreducible D _ hc' hs with h|h
  · left
    apply hi
    rwa [Submodule.map_bot]
  · right
    apply hi
    rw [Submodule.map_top,LinearMap.range_eq_top.mpr (decomposition D P).surjective]
    exact h

end
end Level23.Adelic.Uniform.Tensor
