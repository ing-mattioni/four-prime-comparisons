module
public import Level23.GeoBridgeArtin

/-! Degree-zero cycles as coefficients on the orbits of ordered pairs.
The realization of a cycle is injective, and every element of the
commutant, not only an idempotent, comes from a unique such cycle. -/
@[expose] public section
open Level23.ArtinMotive
namespace Level23.LineB.Corner
noncomputable section

variable {G X k K : Type*} [Group G] [Field k] [Field K]
  (σ : G →* Equiv.Perm X)

def pairRel : Setoid (X × X) where
  r x y := ∃ g, σ g x.1 = y.1 ∧ σ g x.2 = y.2
  iseqv := by
    refine ⟨fun x => ⟨1,by simp⟩,?_,?_⟩
    · rintro x y ⟨g,hg,hg'⟩
      exact ⟨g⁻¹,by rw [← hg,← hg']; simp⟩
    rintro x y z ⟨g,hg,hg'⟩ ⟨h,hh,hh'⟩
    exact ⟨h*g,by simp [hg,hg',hh,hh']⟩

abbrev Orbit := Quotient (pairRel σ)

def pair (x y : X) : Orbit σ := Quotient.mk _ (x,y)

/-- Geometric pairs in a common orbit carry the same coefficient. -/
theorem pair_invariant (g : G) (x y : X) :
    pair σ (σ g x) (σ g y) = pair σ x y :=
  (Quotient.sound (s := pairRel σ) (a := (x,y)) (b := (σ g x,σ g y)) ⟨g,rfl,rfl⟩).symm

def realize : (Orbit σ → k) →ₗ[k] Matrix X X k where
  toFun c := Matrix.of fun x y => c (pair σ x y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem realize_apply (c : Orbit σ → k) (x y : X) :
    realize σ c x y = c (pair σ x y) := rfl

theorem faithful : Function.Injective (realize (k := k) σ) := by
  intro c d h
  funext t
  obtain ⟨⟨x,y⟩,rfl⟩ := Quotient.exists_rep t
  exact congrArg (fun m => m x y) h

variable [Fintype X] [DecidableEq X]

theorem extend_cycle (c : Orbit σ → k) (i : k →+* K) :
    i.mapMatrix (realize σ c) = realize σ (i ∘ c) := rfl

theorem action_apply (g : G) (x y : X) :
    action σ k g x y = if x = σ g y then 1 else 0 := by
  have he : σ g⁻¹ x = y ↔ x = σ g y := by
    rw [map_inv]
    exact (σ g).symm_apply_eq
  simp only [action,LinearMap.toMatrixAlgEquiv'_apply,hZero_apply,Pi.single_apply,he]

theorem right_action (A : Matrix X X k) (g : G) (x y : X) :
    (A * action σ k g) x y = A x (σ g y) := by
  simp [Matrix.mul_apply,action_apply]

theorem left_action (A : Matrix X X k) (g : G) (x y : X) :
    (action σ k g * A) x y = A (σ g⁻¹ x) y := by
  have he (z : X) : x = σ g z ↔ σ g⁻¹ x = z := by
    rw [map_inv]
    exact (σ g).symm_apply_eq.symm
  simp [Matrix.mul_apply,action_apply,he]

theorem invariant_iff (A : Matrix X X k) :
    (∀ g, Commute A (action σ k g)) ↔ ∀ g x y, A (σ g x) (σ g y) = A x y := by
  constructor
  · intro h g x y
    rw [← right_action σ A g (σ g x) y,(h g).eq,left_action]
    simp
  intro h g
  change A * _ = _ * A
  ext x y
  rw [right_action,left_action]
  simpa using h g (σ g⁻¹ x) y

theorem realizes_equivariant (c : Orbit σ → k) :
    ∀ g, Commute (realize σ c) (action σ k g) := by
  rw [invariant_iff]
  intro g x y
  rw [realize_apply,realize_apply,pair_invariant]

theorem full (A : Matrix X X k) (h : ∀ g, Commute A (action σ k g)) :
    ∃! c : Orbit σ → k, realize σ c = A := by
  let c : Orbit σ → k := Quotient.lift (fun t => A t.1 t.2) (by
    rintro x y ⟨g,hx,hy⟩
    rw [← hx,← hy,(invariant_iff σ A).mp h])
  refine ⟨c,rfl,fun d hd => faithful σ ?_⟩
  exact hd

end
end Level23.LineB.Corner
