module

public import Mathlib

/-!
# Reduced degree-zero Artin motives in the finite G-set model

For a finite nonempty G-set X the degree-zero permutation module is the
space of functions on X. Removing constant functions is canonically split
over any field of characteristic zero. The splitting is the correspondence
with matrix entries δᵢⱼ − 1/|X|. The reduced maps below model pullback
modulo constants even for maps which have fibers of unequal sizes.

This construction uses finite sets with a group action. It does not require
a category of motives for positive-dimensional varieties.
-/

@[expose] public section

namespace Level23.ArtinMotive
noncomputable section

variable (k : Type*) [Field k]
variable (X : Type*) [Fintype X]

/-- The kernel of the trace map on functions on the geometric points. -/
def augmentation : Submodule k (X → k) where
  carrier := {f | ∑ x, f x = 0}
  add_mem' {f g} hf hg := by
    change ∑ x, (f x + g x) = 0
    rw [Finset.sum_add_distrib, show ∑ x, f x = 0 from hf, show ∑ x, g x = 0 from hg, add_zero]
  zero_mem' := by change ∑ _ : X, (0 : k) = 0; simp
  smul_mem' a f hf := by
    change ∑ x, a * f x = 0
    rw [← Finset.mul_sum, show ∑ x, f x = 0 from hf, mul_zero]

/-- Correspondence complementary to the constant summand. -/
def projector : Module.End k (X → k) where
  toFun f x := f x - (∑ y, f y) / (Fintype.card X : k)
  map_add' f g := by
    ext x
    simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
    ring
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

variable {k X}

theorem mem_augmentation (f : X → k) : f ∈ augmentation k X ↔ ∑ x, f x = 0 := Iff.rfl

theorem projector_apply (f : X → k) (x : X) :
    projector k X f x = f x - (∑ y, f y) / (Fintype.card X : k) := rfl

theorem projector_fixed (f : X → k) (hf : f ∈ augmentation k X) : projector k X f = f := by
  ext x
  rw [projector_apply, (mem_augmentation f).mp hf, zero_div, sub_zero]

theorem projector_shift (f : X → k) (a : k) [CharZero k] [Nonempty X] :
    projector k X (fun x ↦ f x - a) = projector k X f := by
  have hn : (Fintype.card X : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x
  simp only [projector_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem projector_mem [CharZero k] [Nonempty X] (f : X → k) :
    projector k X f ∈ augmentation k X := by
  have hn : (Fintype.card X : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [mem_augmentation, projector_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

variable (k X)

theorem projector_idempotent [CharZero k] [Nonempty X] :
    IsIdempotentElem (projector k X) := by
  change projector k X * projector k X = projector k X
  apply LinearMap.ext
  exact fun f ↦ projector_fixed _ (projector_mem f)

theorem projector_image [CharZero k] [Nonempty X] :
    LinearMap.range (projector k X) = augmentation k X := by
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    exact projector_mem x
  · exact fun h ↦ ⟨f, projector_fixed f h⟩

theorem projector_kernel [CharZero k] [Nonempty X] (f : X → k) :
    projector k X f = 0 ↔ ∃ a : k, ∀ x, f x = a := by
  constructor
  · intro h
    exact ⟨_, fun x ↦ sub_eq_zero.mp (show f x - (∑ y, f y) / (Fintype.card X : k) = 0 from
      congrFun h x)⟩
  · rintro ⟨a, ha⟩
    have hn : (Fintype.card X : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    ext x
    simp [projector_apply, ha, mul_div_cancel_left₀ _ hn]

/-- The actual matrix entries of the correspondence over the coefficient field. -/
theorem projector_matrix [DecidableEq X] (x y : X) :
    LinearMap.toMatrix' (projector k X) x y =
      (if x = y then 1 else 0) - 1 / (Fintype.card X : k) := by
  simp [LinearMap.toMatrix'_apply, projector_apply, Pi.single_apply, eq_comm]

variable {Γ : Type*} [Group Γ] {X} (σ : Γ →* Equiv.Perm X)

/-- Degree-zero permutation representation on functions, with pullback by g⁻¹. -/
def hZero : Representation k Γ (X → k) where
  toFun g :=
    { toFun := fun f x ↦ f (σ g⁻¹ x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    ext f x
    change f (σ (1 : Γ)⁻¹ x) = f x
    simp
  map_mul' g h := by
    ext f x
    change f (σ (g*h)⁻¹ x) = f (σ h⁻¹ (σ g⁻¹ x))
    rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply]

variable {k σ}

omit [Fintype X] in
theorem hZero_apply (g : Γ) (f : X → k) (x : X) :
    hZero k σ g f x = f (σ g⁻¹ x) := rfl

theorem sum_hZero (g : Γ) (f : X → k) :
    ∑ x, hZero k σ g f x = ∑ x, f x :=
  Equiv.sum_comp (σ g⁻¹) f

theorem projector_equivariant (g : Γ) (f : X → k) :
    projector k X (hZero k σ g f) = hZero k σ g (projector k X f) := by
  ext x
  rw [projector_apply, sum_hZero]
  rfl

theorem hZero_mem (g : Γ) (f : augmentation k X) :
    hZero k σ g f.val ∈ augmentation k X := by
  rw [mem_augmentation, sum_hZero]
  exact f.property

variable (k σ)

/-- Representation carried by the image of the projector. -/
def reduced : Representation k Γ (augmentation k X) where
  toFun g := (hZero k σ g).restrict (fun f hf ↦ hZero_mem (σ := σ) g ⟨f,hf⟩)
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change hZero k σ 1 f.val = f.val
    rw [map_one]; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change hZero k σ (g*h) f.val = hZero k σ g (hZero k σ h f.val)
    rw [map_mul]; rfl

variable {k σ}

theorem reduced_apply (g : Γ) (f : augmentation k X) (x : X) :
    (reduced k σ g f).val x = f.val (σ g⁻¹ x) := rfl

section Rational

/-- An idempotent rational correspondence on a finite permutation object,
written as its intertwining operator on the rational permutation module. -/
structure Summand (σ : Γ →* Equiv.Perm X) where
  operator : Module.End ℚ (X → ℚ)
  idem : IsIdempotentElem operator
  equivariant : ∀ (g : Γ) (f : X → ℚ), operator (hZero ℚ σ g f) = hZero ℚ σ g (operator f)

/-- The reduced Artin summand on the given finite G-set. -/
def reducedMotive [Nonempty X] (σ : Γ →* Equiv.Perm X) : Summand σ where
  operator := projector ℚ X
  idem := projector_idempotent _ _
  equivariant := projector_equivariant

variable (k X) [CharZero k]

/-- Extending the coefficients of the rational correspondence produces the
characteristic-zero projector, in particular its complex realization. -/
theorem projector_scalar_extension [DecidableEq X] :
    (LinearMap.toMatrix' (projector ℚ X)).map (algebraMap ℚ k)
      = LinearMap.toMatrix' (projector k X) := by
  ext i j
  rw [Matrix.map_apply, projector_matrix, projector_matrix]
  split <;> simp

theorem projector_scalar_extension_image [Nonempty X] [DecidableEq X] :
    LinearMap.range (Matrix.toLin'
      ((LinearMap.toMatrix' (projector ℚ X)).map (algebraMap ℚ k))) = augmentation k X := by
  rw [projector_scalar_extension, Matrix.toLin'_toMatrix', projector_image]

variable [Nonempty X]

/-- The direct-sum splitting into the constant and augmentation parts. -/
def split : (X → k) ≃ₗ[k] k × augmentation k X where
  toFun f := ((∑ x, f x) / (Fintype.card X : k), ⟨projector k X f, projector_mem f⟩)
  invFun v x := v.2.val x + v.1
  left_inv f := by
    ext x
    exact sub_add_cancel _ _
  right_inv v := by
    obtain ⟨a, f⟩ := v
    have hn : (Fintype.card X : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have ht : (∑ x, (f.val x + a)) / (Fintype.card X : k) = a := by
      rw [Finset.sum_add_distrib, show ∑ x, f.val x = 0 from f.property,
        zero_add, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel_left₀ _ hn]
    refine Prod.ext ht (Subtype.ext ?_)
    ext x
    change f.val x + a - _ = _
    rw [ht, add_sub_cancel_right]
  map_add' f g := by
    refine Prod.ext ?_ (Subtype.ext (map_add (projector k X) _ _))
    exact (congrArg (fun c : k ↦ c / Fintype.card X)
      (Finset.sum_add_distrib (s := Finset.univ) (f := f) (g := g))).trans (add_div ..)
  map_smul' c f := by
    refine Prod.ext ?_ (Subtype.ext (map_smul (projector k X) _ _))
    change (∑ x, c * f x) / _ = c * _
    rw [← Finset.mul_sum, mul_div_assoc]

variable {X}

/-- Equivariant decomposition of the permutation representation. -/
def decomposition (σ : Γ →* Equiv.Perm X) :
    (hZero k σ).Equiv ((Representation.trivial k Γ k).prod (reduced k σ)) :=
  .mk (split k X) fun g ↦ by
    apply LinearMap.ext
    intro f
    refine Prod.ext ?_ (Subtype.ext (projector_equivariant (σ := σ) g f))
    exact congrArg (fun c : k ↦ c / Fintype.card X) (sum_hZero (σ := σ) g f)

variable (X)

/-- Removing one copy of the trivial representation lowers the dimension by one. -/
theorem dimension : Module.finrank k (augmentation k X) + 1 = Fintype.card X := by
  have h := (split k X).finrank_eq
  rw [Module.finrank_pi, Module.finrank_prod, Module.finrank_self] at h
  exact (add_comm _ _).trans h.symm

end Rational

section Functoriality

variable (k) [CharZero k] [Nonempty X]
variable {Y Z : Type*} [Fintype Y] [Nonempty Y] [Fintype Z]

/-- Pullback on reduced functions, normalized by subtracting the new mean. -/
def pull (f : X → Y) : augmentation k Y →ₗ[k] augmentation k X where
  toFun v := ⟨projector k X (v.val ∘ f), projector_mem _⟩
  map_add' v w := Subtype.ext (map_add (projector k X) (v.val ∘ f) (w.val ∘ f))
  map_smul' c v := Subtype.ext (map_smul (projector k X) c (v.val ∘ f))

theorem pull_id : pull k (id : X → X) = LinearMap.id := by
  apply LinearMap.ext
  exact fun v ↦ Subtype.ext (projector_fixed v.val v.property)

theorem pull_comp (f : X → Y) (g : Y → Z) :
    pull k (g ∘ f) = (pull k f).comp (pull k g) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact (projector_shift (v.val ∘ g ∘ f)
    ((∑ y, v.val (g y)) / (Fintype.card Y : k))).symm

/-- A G-equivariant map gives an intertwiner in the opposite direction. -/
def pullEquivariant (σ : Γ →* Equiv.Perm X) (τ : Γ →* Equiv.Perm Y)
    (f : X → Y) (hf : ∀ g x, f (σ g x) = τ g (f x)) :
    (reduced k τ).IntertwiningMap (reduced k σ) where
  toLinearMap := pull k f
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change projector k X ((hZero k τ g v.val) ∘ f) =
      hZero k σ g (projector k X (v.val ∘ f))
    rw [← projector_equivariant]
    congr 1
    ext x
    simp only [Function.comp_apply, hZero_apply, hf]

end Functoriality

end
end Level23.ArtinMotive
