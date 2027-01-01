module
public import Level23.MotivePermutation

/-!
# Finite-image representations as summands of permutation representations

Use one copy of the regular G-set per basis vector. The orbit map into
functions uses inverse translation. The averaging retraction uses forward
translation. Their composite gives an explicit equivariant projector.
For an infinite group with finite image we first divide by the kernel.

Over ℚ this produces a rational correspondence in the finite G-set model.
No identification with geometric objects of positive dimension is assumed.
-/

@[expose] public section

namespace Level23.ArtinMotive
noncomputable section

open Representation
open scoped Classical

universe u v w

variable {k : Type v} [Field k] {G : Type u} [Group G]
  {V : Type w} [AddCommGroup V] [Module k V]
  {X : Type*} {ι : Type*}

/-- A representation with specified embedding and retraction on functions
on a G-set. Both maps commute with the action. -/
structure PermutationSplit (ρ : Representation k G V) (σ : G →* Equiv.Perm X) where
  embed : ρ.IntertwiningMap (hZero k σ)
  retract : (hZero k σ).IntertwiningMap ρ
  split : Function.LeftInverse retract embed

namespace PermutationSplit

variable {ρ : Representation k G V} {σ : G →* Equiv.Perm X} (s : PermutationSplit ρ σ)

/-- Idempotent intertwining operator of a split permutation realization. -/
def project : (hZero k σ).IntertwiningMap (hZero k σ) := s.embed.comp s.retract

theorem project_apply (f : X → k) : s.project f = s.embed (s.retract f) := rfl

theorem equivariant (g : G) (f : X → k) :
    s.project (hZero k σ g f) = hZero k σ g (s.project f) :=
  IntertwiningMap.isIntertwining _ _ s.project g f

theorem idempotent : IsIdempotentElem s.project.toLinearMap := by
  apply LinearMap.ext
  intro f
  exact congrArg s.embed (s.split (s.retract f))

theorem image : LinearMap.range s.project.toLinearMap = LinearMap.range s.embed.toLinearMap := by
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨s.retract x, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨s.embed v, congrArg s.embed (s.split v)⟩

theorem complement : IsCompl s.project.range.toSubmodule s.project.ker.toSubmodule :=
  LinearMap.IsIdempotentElem.isCompl s.idempotent

/-- Identify the original representation with the image, intertwining the
action on the actual range subrepresentation. -/
def imageEquiv : ρ.Equiv s.project.range.toRepresentation :=
  .mk
    { toFun := fun v ↦ ⟨s.embed v, s.embed v, congrArg s.embed (s.split v)⟩
      invFun := fun f ↦ s.retract f.val
      left_inv := s.split
      right_inv := fun f ↦ Subtype.ext ((LinearMap.IsIdempotentElem.mem_range_iff s.idempotent).mp f.property)
      map_add' := fun x y ↦ Subtype.ext (map_add s.embed x y)
      map_smul' := fun c v ↦ Subtype.ext (map_smul s.embed c v) }
    fun g ↦ LinearMap.ext fun v ↦ Subtype.ext (IntertwiningMap.isIntertwining _ _ s.embed g v)

theorem image_rank :
    Module.finrank k (LinearMap.range s.project.toLinearMap) = Module.finrank k V :=
  s.imageEquiv.toLinearEquiv.finrank_eq.symm

/-- Precomposing both actions with a group homomorphism preserves the splitting. -/
def pullback {Γ : Type*} [Group Γ] (q : Γ →* G) :
    PermutationSplit (ρ.comp q) (σ.comp q) := by
  have h (g : Γ) : hZero k (σ.comp q) g = hZero k σ (q g) := by
    ext f x
    rw [hZero_apply, hZero_apply, MonoidHom.comp_apply, map_inv]
  refine ⟨⟨s.embed.toLinearMap, ?_⟩, ⟨s.retract.toLinearMap, ?_⟩, s.split⟩
  · intro g
    rw [h]
    exact s.embed.isIntertwining' (q g)
  · intro g
    rw [h]
    exact s.retract.isIntertwining' (q g)

end PermutationSplit

/-- Left translation on the group coordinate, fixing each copy label. -/
def translation (G : Type*) [Group G] (ι : Type*) : G →* Equiv.Perm (G × ι) where
  toFun g := Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl ι)
  map_one' := by
    apply Equiv.ext
    rintro ⟨x,i⟩
    exact Prod.ext (one_mul x) rfl
  map_mul' g h := by
    apply Equiv.ext
    rintro ⟨x,i⟩
    exact Prod.ext (mul_assoc g h x) rfl

theorem translation_apply (g h : G) (i : ι) : translation G ι g (h,i) = (g*h,i) := rfl

section Regular

variable (ρ : Representation k G V) (b : V ≃ₗ[k] (ι → k))

/-- Coordinates of the inverse orbit, as an equivariant map. -/
def orbitEmbed : ρ.IntertwiningMap (hZero k (translation G ι)) where
  toLinearMap :=
    { toFun := fun v x ↦ b (ρ x.1⁻¹ v) x.2
      map_add' := fun v w ↦ by ext x; simp
      map_smul' := fun c v ↦ by ext x; simp }
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    funext ⟨h,i⟩
    change b (ρ h⁻¹ (ρ g v)) i = b (ρ (g⁻¹ * h)⁻¹ v) i
    rw [mul_inv_rev, inv_inv, map_mul]
    rfl

theorem orbitEmbed_apply (v : V) (g : G) (i : ι) :
    orbitEmbed ρ b v (g,i) = b (ρ g⁻¹ v) i := rfl

variable [Fintype G]

def averageOrbit : (G × ι → k) →ₗ[k] V :=
  (Fintype.card G : k)⁻¹ • ∑ g : G,
    (ρ g).comp (b.symm.toLinearMap.comp (LinearMap.funLeft k k (fun i ↦ (g,i))))

theorem averageOrbit_apply (f : G × ι → k) :
    averageOrbit ρ b f =
      (Fintype.card G : k)⁻¹ • ∑ g : G, ρ g (b.symm (fun i ↦ f (g,i))) := by
  rw [averageOrbit, LinearMap.smul_apply, LinearMap.sum_apply]
  rfl

/-- Average the coordinates over the group, transporting by the forward action. -/
def orbitRetract : (hZero k (translation G ι)).IntertwiningMap ρ where
  toLinearMap := averageOrbit ρ b
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    change averageOrbit ρ b (hZero k (translation G ι) g f) = ρ g (averageOrbit ρ b f)
    rw [averageOrbit_apply, averageOrbit_apply, map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft g)
      (fun h ↦ ρ h (b.symm (fun i ↦ hZero k (translation G ι) g f (h,i))))]
    have em (h : G) : Equiv.mulLeft g h = g*h := rfl
    simp only [em, hZero_apply, translation_apply, inv_mul_cancel_left,
      map_mul, Module.End.mul_apply]

theorem orbitRetract_apply (f : G × ι → k) :
    orbitRetract ρ b f =
      (Fintype.card G : k)⁻¹ • ∑ g : G, ρ g (b.symm (fun i ↦ f (g,i))) :=
  averageOrbit_apply ρ b f

variable [CharZero k]

/-- Every term of the average of an embedded vector is that same vector. -/
theorem orbit_split (v : V) : orbitRetract ρ b (orbitEmbed ρ b v) = v := by
  have hn : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h (g : G) : ρ g (b.symm (fun i ↦ orbitEmbed ρ b v (g,i))) = v := by
    change ρ g (b.symm (b (ρ g⁻¹ v))) = v
    rw [LinearEquiv.symm_apply_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [orbitRetract_apply]
  simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
    inv_smul_smul₀ hn]

/-- One regular orbit for each coordinate of the chosen basis. -/
def regularSplit : PermutationSplit ρ (translation G ι) :=
  ⟨orbitEmbed ρ b, orbitRetract ρ b, orbit_split ρ b⟩

/-- A finite permutation realization in arbitrary finite dimension. -/
def finiteGroupSplit [FiniteDimensional k V] :
    PermutationSplit ρ (translation G (Fin (Module.finrank k V))) :=
  regularSplit ρ (Module.finBasis k V).equivFun

end Regular

section FiniteImage

variable (ρ : Representation k G V)

/-- The faithful quotient used as a finite translation group. -/
abbrev imageGroup := G ⧸ ρ.asGroupHom.ker

/-- Descend the original representation to its image group. -/
def descent : Representation k (imageGroup ρ) V :=
  (Units.coeHom _).comp (QuotientGroup.kerLift ρ.asGroupHom)

theorem descent_apply (g : G) : descent ρ (QuotientGroup.mk' ρ.asGroupHom.ker g) = ρ g := rfl

theorem descent_injective : Function.Injective (descent ρ) := by
  intro g h e
  exact QuotientGroup.kerLift_injective ρ.asGroupHom (Units.ext e)

theorem finite_imageGroup (hf : (Set.range ρ).Finite) : Finite (imageGroup ρ) := by
  have : Finite (Set.range ρ) := hf
  have hm (g : imageGroup ρ) : descent ρ g ∈ Set.range ρ := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective ρ.asGroupHom.ker g
    exact ⟨x, rfl⟩
  let j : imageGroup ρ → Set.range ρ := fun g ↦ ⟨descent ρ g, hm g⟩
  exact Finite.of_injective j (fun _ _ h ↦ descent_injective ρ (congrArg Subtype.val h))

/-- The G-action on the finite set of quotient elements times coordinate labels. -/
def imageAction : G →* Equiv.Perm (imageGroup ρ × Fin (Module.finrank k V)) :=
  (translation (imageGroup ρ) _).comp (QuotientGroup.mk' ρ.asGroupHom.ker)

variable [CharZero k] [FiniteDimensional k V]

/-- Every finite-dimensional representation with finite image is a direct summand
of a finite permutation module, even when the acting group is infinite. -/
def finiteImageSplit (hf : (Set.range ρ).Finite) : PermutationSplit ρ (imageAction ρ) := by
  let _ := finite_imageGroup ρ hf
  let _ := Fintype.ofFinite (imageGroup ρ)
  exact (finiteGroupSplit (descent ρ)).pullback (QuotientGroup.mk' ρ.asGroupHom.ker)

theorem finite_image_envelope (hf : (Set.range ρ).Finite) :
    ∃ (Y : Type u) (_ : Fintype Y) (τ : G →* Equiv.Perm Y)
      (P : (hZero k τ).IntertwiningMap (hZero k τ)),
      IsIdempotentElem P.toLinearMap ∧ Nonempty (ρ.Equiv P.range.toRepresentation) := by
  let _ := finite_imageGroup ρ hf
  let _ := Fintype.ofFinite (imageGroup ρ)
  let s := finiteImageSplit ρ hf
  exact ⟨_, inferInstance, imageAction ρ, s.project, s.idempotent, ⟨s.imageEquiv⟩⟩

end FiniteImage

section Rational

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- A rational splitting defines a rational Artin summand. -/
def PermutationSplit.motive {ρ : Representation ℚ G W} {σ : G →* Equiv.Perm X}
    (s : PermutationSplit ρ σ) : Summand σ :=
  ⟨s.project.toLinearMap, s.idempotent, s.equivariant⟩

/-- Realize a rational summand on the range of its correspondence. -/
def Summand.realization {σ : G →* Equiv.Perm X} (M : Summand σ) :
    Representation ℚ G (LinearMap.range M.operator) :=
  let f : (hZero ℚ σ).IntertwiningMap (hZero ℚ σ) :=
    ⟨M.operator, fun g ↦ LinearMap.ext (M.equivariant g)⟩
  f.range.toRepresentation

/-- The realization recovers the representation over ℚ, equivariantly. -/
def PermutationSplit.realizationEquiv {ρ : Representation ℚ G W}
    {σ : G →* Equiv.Perm X} (s : PermutationSplit ρ σ) : ρ.Equiv s.motive.realization :=
  s.imageEquiv

theorem rational_envelope [FiniteDimensional ℚ W] (ρ : Representation ℚ G W)
    (hf : (Set.range ρ).Finite) :
    ∃ (Y : Type u) (_ : Fintype Y) (τ : G →* Equiv.Perm Y) (M : Summand τ),
      Nonempty (ρ.Equiv M.realization) := by
  let _ := finite_imageGroup ρ hf
  let _ := Fintype.ofFinite (imageGroup ρ)
  let s := finiteImageSplit ρ hf
  exact ⟨_, inferInstance, imageAction ρ, s.motive, ⟨s.realizationEquiv⟩⟩

end Rational

end
end Level23.ArtinMotive
