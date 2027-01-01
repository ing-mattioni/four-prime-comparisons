module
public import Level23.ArtinMotive

/-!
# All equivariant projectors on the three embeddings

Over any characteristic-zero field the two simple images are the constants
and the trace kernel.  The proof works with arbitrary equivariant linear
idempotents, not just those initially defined over the rationals.
-/

@[expose] public section

namespace Level23.ArtinMotive
noncomputable section

open Artin CubicField
local notation "Ω" => Points F
local notation "σ" => pointsAction F

/-- An idempotent on degree-zero cohomology commuting with absolute Galois. -/
structure CubicProjector (k : Type*) [Field k] where
  op : Module.End k (Ω → k)
  idem : IsIdempotentElem op
  equivariant : ∀ (g : Absolute) (f : Ω → k),
    op (hZero k σ g f) = hZero k σ g (op f)

namespace CubicProjector
variable {k : Type*} [Field k] (P : CubicProjector k)

def image : Subrepresentation (hZero k σ) where
  toSubmodule := LinearMap.range P.op
  apply_mem_toSubmodule g := by
    rintro _ ⟨f,rfl⟩
    exact ⟨_,P.equivariant g f⟩

/-- The actual action on the range of the idempotent. -/
def rep : Representation k Absolute (LinearMap.range P.op) := P.image.toRepresentation

theorem rep_apply (g : Absolute) (x : LinearMap.range P.op) :
    (P.rep g x).val = hZero k σ g x.val := rfl

theorem fixed (v : Ω → k) : P.op (P.op v) = P.op v :=
  LinearMap.congr_fun (show P.op * P.op = P.op from P.idem) v

/-- The image of a constant function is constant by transitivity. -/
theorem constant (c : k) (x y : Ω) : P.op (fun _ ↦ c) x = P.op (fun _ ↦ c) y := by
  classical
  obtain ⟨g,hg⟩ := points_surjective (Equiv.swap x y)
  have he := congrFun (P.equivariant g⁻¹ (fun _ ↦ c)) x
  rw [hZero_apply, inv_inv, hg, Equiv.swap_apply_left] at he
  exact he

theorem constant_dichotomy :
    (∀ a : k, P.op (fun _ ↦ a) = 0) ∨ ∀ a : k, P.op (fun _ ↦ a) = fun _ ↦ a := by
  let c := P.op (fun _ ↦ 1) (points 0)
  have h (a : k) : P.op (fun _ ↦ a) = fun _ ↦ a * c := by
    rw [show (fun _ : Ω ↦ a) = a • (fun _ ↦ (1:k)) by ext; simp, map_smul]
    funext x
    exact congrArg (a * ·) (P.constant 1 x (points 0))
  have he : c * c = c := by
    have hh := P.fixed (fun _ ↦ 1)
    rw [h 1, one_mul, h c] at hh
    exact congrFun hh (points 0)
  rcases mul_eq_zero.mp (show c * (c - 1) = 0 by rw [mul_sub,he,mul_one,sub_self]) with e|e
  · exact Or.inl fun a ↦ by rw [h a, e, mul_zero]; rfl
  · exact Or.inr fun a ↦ by rw [h a, sub_eq_zero.mp e, mul_one]

/-- Every difference of two point masses has trace-zero image. -/
theorem difference_mem [DecidableEq Ω] (i j : Ω) :
    P.op (difference k i j).val ∈ augmentation k Ω := by
  let f : Ω → k := fun x ↦ if x = i then 1 else 0
  obtain ⟨g,hg⟩ := points_surjective (Equiv.swap i j)
  have he : (difference k i j).val = f - hZero k σ g⁻¹ f := by
    ext x
    have h : Equiv.swap i j x = i ↔ x = j := by
      simpa using (Equiv.swap i j).injective.eq_iff (a := x) (b := j)
    simp only [difference_apply, Pi.sub_apply, hZero_apply, inv_inv, hg, f, h]
  rw [he,map_sub,P.equivariant,mem_augmentation]
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,sum_hZero,sub_self]

theorem reduced_mem (x : augmentation k Ω) : P.op x.val ∈ augmentation k Ω := by
  classical
  rw [← basis_expansion (points 0) x]
  change P.op ((augmentation k Ω).subtype _) ∈ _
  rw [map_sum,map_sum]
  refine Submodule.sum_mem _ (fun i _ ↦ ?_)
  rw [map_smul,map_smul]
  exact Submodule.smul_mem _ _ (P.difference_mem i (points 0))

/-- The restriction to the trace kernel is an intertwiner. -/
def onPlane : (reduced k σ).IntertwiningMap (reduced k σ) where
  toLinearMap := (P.op.comp (augmentation k Ω).subtype).codRestrict _ P.reduced_mem
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (P.equivariant g x.val)

variable [CharZero k]

theorem reduced_dichotomy :
    (∀ x : augmentation k Ω, P.op x.val = 0) ∨ ∀ x : augmentation k Ω, P.op x.val = x.val := by
  have := cubic_irreducible k
  rcases Representation.IsIrreducible.injective_or_eq_zero P.onPlane with h|h
  · right
    intro x
    have he : P.onPlane (P.onPlane x) = P.onPlane x := Subtype.ext (P.fixed x.val)
    exact congrArg Subtype.val (h he)
  · left
    intro x
    exact congrArg (fun T : (reduced k σ).IntertwiningMap (reduced k σ) ↦ (T x).val) h

/-- Four projectors, with the two middle summands defined over ℚ. -/
theorem classify : P.op = 0 ∨ P.op = 1 ∨ P.op = 1 - projector k Ω ∨ P.op = projector k Ω := by
  let mean (v : Ω → k) := (∑ x, v x) / (Fintype.card Ω : k)
  have h (v : Ω → k) : P.op v = P.op (projector k Ω v) + P.op (fun _ ↦ mean v) := by
    rw [← map_add]
    congr 1
    ext x
    exact (sub_add_cancel _ _).symm
  rcases P.constant_dichotomy with hc|hc <;> rcases P.reduced_dichotomy with hr|hr
  · left
    apply LinearMap.ext
    intro v
    rw [h v,hc,hr ⟨_,projector_mem v⟩,add_zero]
    rfl
  · right; right; right
    apply LinearMap.ext
    intro v
    rw [h v,hc,hr ⟨_,projector_mem v⟩,add_zero]
  · right; right; left
    apply LinearMap.ext
    intro v
    rw [h v,hc,hr ⟨_,projector_mem v⟩,zero_add]
    ext x
    exact (sub_sub_cancel _ _).symm
  · right; left
    apply LinearMap.ext
    intro v
    rw [h v,hc,hr ⟨_,projector_mem v⟩]
    ext x
    exact sub_add_cancel _ _

theorem line_range (h : P.op = 1 - projector k Ω) :
    LinearMap.range P.op = LinearMap.ker (projector k Ω) := by
  ext f
  rw [h,LinearMap.mem_ker]
  constructor
  · rintro ⟨v,rfl⟩
    change projector k Ω (v - projector k Ω v) = 0
    rw [map_sub,projector_fixed _ (projector_mem _),sub_self]
  · intro hf
    exact ⟨f,show f - projector k Ω f = f by rw [hf,sub_zero]⟩

theorem plane_range (h : P.op = projector k Ω) : LinearMap.range P.op = augmentation k Ω := by
  rw [h,projector_image]

theorem line_constant (h : P.op = 1 - projector k Ω) (x : LinearMap.range P.op) (i j : Ω) :
    x.val i = x.val j := by
  have hx : x.val ∈ LinearMap.ker (projector k Ω) := (P.line_range h).le x.property
  rw [LinearMap.mem_ker, projector_kernel] at hx
  obtain ⟨_,hx⟩ := hx
  exact (hx i).trans (hx j).symm

/-- Evaluation at one point identifies the constant summand with the trivial line. -/
def line_equiv (h : P.op = 1 - projector k Ω) :
    P.rep.Equiv (Representation.trivial k Absolute k) := by
  let e : LinearMap.range P.op ≃ₗ[k] k :=
    { toFun := fun x ↦ x.val (points 0)
      invFun := fun c ↦ ⟨fun _ ↦ c, by
        rw [P.line_range h,LinearMap.mem_ker,projector_kernel]
        exact ⟨c,fun _ ↦ rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ P.line_constant h x _ i)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact .mk e fun g ↦ LinearMap.ext (fun x ↦ P.line_constant h x (σ g⁻¹ (points 0)) (points 0))

/-- The nonconstant image is precisely the trace kernel, as a representation. -/
def plane_equiv (h : P.op = projector k Ω) : P.rep.Equiv (reduced k σ) :=
  .mk (LinearEquiv.ofEq _ _ (P.plane_range h)) (fun _ ↦ LinearMap.ext (fun _ ↦ Subtype.ext rfl))

theorem line_rank (h : P.op = 1 - projector k Ω) :
    Module.finrank k (LinearMap.range P.op) = 1 :=
  (P.line_equiv h).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)

theorem plane_rank (h : P.op = projector k Ω) :
    Module.finrank k (LinearMap.range P.op) = 2 := by
  rw [P.plane_range h,cubic_dimension]

section
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k Absolute V} {τ : Representation k Absolute W}

omit [CharZero k] in
theorem equiv_simple (e : ρ.Equiv τ) : ρ.IsIrreducible ↔ τ.IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule,
    Representation.irreducible_iff_isSimpleModule_asModule]
  exact LinearMap.isSimpleModule_iff_of_bijective
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ τ e.toIntertwiningMap)
    e.toLinearEquiv.bijective

end

omit [CharZero k] in
theorem trivial_simple (k : Type*) [Field k] :
    (Representation.trivial k Absolute k).IsIrreducible := by
  let ρ := Representation.trivial k Absolute k
  have : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥,⊤,fun h ↦ ?_⟩
    exact (bot_ne_top : (⊥ : Submodule k k) ≠ ⊤) (congrArg Subrepresentation.toSubmodule h)
  apply IsSimpleOrder.of_forall_eq_top
  intro W h
  have hw : W.toSubmodule ≠ ⊥ := fun he ↦ h (Subrepresentation.toSubmodule_injective he)
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  apply Subrepresentation.toSubmodule_injective
  apply top_unique
  intro y _
  simpa [smul_eq_mul,hx0] using W.toSubmodule.smul_mem (y / x) hx

omit [CharZero k] in
theorem not_zero (h : P.op = 0) : ¬ P.rep.IsIrreducible := by
  intro hs
  have hb : ∀ x : LinearMap.range P.op, x = 0 := by
    intro x
    have h0 : LinearMap.range P.op = ⊥ := LinearMap.range_eq_bot.mpr h
    exact Subtype.ext (h0.le x.property)
  apply (bot_ne_top : (⊥ : Subrepresentation P.rep) ≠ ⊤)
  apply Subrepresentation.toSubmodule_injective
  apply top_unique
  intro x _
  exact hb x

theorem not_one (h : P.op = 1) : ¬ P.rep.IsIrreducible := by
  have hi (f : Ω → k) : f ∈ LinearMap.range P.op := ⟨f,by rw [h]; rfl⟩
  let W : Subrepresentation P.rep :=
    { toSubmodule := (augmentation k Ω).comap (LinearMap.range P.op).subtype
      apply_mem_toSubmodule := fun g x hx ↦ show hZero k σ g x.val ∈ augmentation k Ω from by
        rw [mem_augmentation,sum_hZero]
        exact hx }
  intro hs
  rcases IsSimpleOrder.eq_bot_or_eq_top W with hw|hw
  · classical
    let x := difference k (points 0) (points 1)
    have hx : (⟨x.val,hi x.val⟩ : LinearMap.range P.op) ∈ W.toSubmodule := x.property
    rw [hw] at hx
    have he : (⟨x.val,hi x.val⟩ : LinearMap.range P.op) = 0 := hx
    have hz : x.val = 0 := congrArg (fun y : LinearMap.range P.op ↦ y.val) he
    exact difference_ne (points 0) (points 1) (points.injective.ne (by decide)) (Subtype.ext hz)
  · have hx : (⟨fun _ ↦ (1:k),hi _⟩ : LinearMap.range P.op) ∈ W.toSubmodule := by
      rw [hw]
      exact Submodule.mem_top
    have he : (fun _ : Ω ↦ (1:k)) ∈ augmentation k Ω := hx
    rw [mem_augmentation,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at he
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) he

/-- Simplicity is tested on the actual subrepresentation, with no extra
nonzero or rank premise. -/
theorem simple_iff : P.rep.IsIrreducible ↔ P.op = 1 - projector k Ω ∨ P.op = projector k Ω := by
  constructor
  · intro hs
    rcases P.classify with h|h|h
    · exact (P.not_zero h hs).elim
    · exact (P.not_one h hs).elim
    · exact h
  · rintro (h|h)
    · exact (equiv_simple (P.line_equiv h)).mpr (trivial_simple k)
    · exact (equiv_simple (P.plane_equiv h)).mpr (cubic_irreducible k)

variable {K : Type*} [Field K] (i : k →+* K)
open scoped Classical

/-- Scalar extension in the canonical basis of geometric points. -/
def scalar (i : k →+* K) (T : Module.End k (Ω → k)) : Module.End K (Ω → K) :=
  Matrix.toLin' ((LinearMap.toMatrix' T).map i)

omit [CharZero k] in
theorem scalar_zero : scalar i 0 = 0 := by
  suffices hh : (LinearMap.toMatrix' (0 : Module.End k (Ω → k))).map i =
      LinearMap.toMatrix' (0 : Module.End K (Ω → K)) by
    rw [scalar,hh,Matrix.toLin'_toMatrix']
  ext x y
  rw [Matrix.map_apply,LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply]
  exact map_zero i

omit [CharZero k] in
theorem scalar_one : scalar i 1 = 1 := by
  suffices hh : (LinearMap.toMatrix' (1 : Module.End k (Ω → k))).map i =
      LinearMap.toMatrix' (1 : Module.End K (Ω → K)) by
    rw [scalar,hh,Matrix.toLin'_toMatrix']
  ext x y
  simp only [Matrix.map_apply,LinearMap.toMatrix'_apply,Module.End.one_apply,Pi.single_apply]
  split <;> simp

omit [CharZero k] in
theorem scalar_plane : scalar i (projector k Ω) = projector K Ω := by
  suffices hh : (LinearMap.toMatrix' (projector k Ω)).map i =
      LinearMap.toMatrix' (projector K Ω) by
    rw [scalar,hh,Matrix.toLin'_toMatrix']
  ext x y
  rw [Matrix.map_apply,projector_matrix,projector_matrix]
  split <;> simp

omit [CharZero k] in
theorem scalar_line : scalar i (1 - projector k Ω) = 1 - projector K Ω := by
  suffices hh : (LinearMap.toMatrix' (1 - projector k Ω)).map i =
      LinearMap.toMatrix' (1 - projector K Ω) by
    rw [scalar,hh,Matrix.toLin'_toMatrix']
  ext x y
  simp only [Matrix.map_apply,LinearMap.toMatrix'_apply,LinearMap.sub_apply,
    Module.End.one_apply,Pi.sub_apply,projector_apply,sub_sub_cancel,Pi.single_apply]
  simp

variable [CharZero K]

def extend : CubicProjector K where
  op := scalar i P.op
  idem := by
    rcases P.classify with h|h|h|h
    · rw [h,scalar_zero,isIdempotentElem_iff,zero_mul]
    · rw [h,scalar_one,isIdempotentElem_iff,one_mul]
    · rw [h,scalar_line]
      exact (projector_idempotent _ _).one_sub
    · rw [h,scalar_plane]
      exact projector_idempotent _ _
  equivariant g f := by
    rcases P.classify with h|h|h|h
    · rw [h,scalar_zero,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
    · rw [h,scalar_one]; rfl
    · rw [h,scalar_line,LinearMap.sub_apply,LinearMap.sub_apply,Module.End.one_apply,
        Module.End.one_apply,projector_equivariant,map_sub]
    · rw [h,scalar_plane,projector_equivariant]

theorem extend_line (h : P.op = 1 - projector k Ω) :
    (P.extend i).op = 1 - projector K Ω := by
  change scalar i P.op = _
  rw [h,scalar_line]

theorem extend_plane (h : P.op = projector k Ω) :
    (P.extend i).op = projector K Ω := by
  change scalar i P.op = _
  rw [h,scalar_plane]

theorem extend_simple (h : P.rep.IsIrreducible) : (P.extend i).rep.IsIrreducible :=
  (P.extend i).simple_iff.mpr ((P.simple_iff.mp h).imp (P.extend_line i) (P.extend_plane i))

theorem extend_rank (h : P.rep.IsIrreducible) :
    Module.finrank K (LinearMap.range (P.extend i).op) = Module.finrank k (LinearMap.range P.op) := by
  rcases P.simple_iff.mp h with he|he
  · rw [P.line_rank he, (P.extend i).line_rank (P.extend_line i he)]
  · rw [P.plane_rank he, (P.extend i).plane_rank (P.extend_plane i he)]

variable (k)

def line : CubicProjector k where
  op := 1 - projector k Ω
  idem := (projector_idempotent _ _).one_sub
  equivariant g f := by
    rw [LinearMap.sub_apply,LinearMap.sub_apply,Module.End.one_apply,
        Module.End.one_apply,projector_equivariant,map_sub]

def plane : CubicProjector k where
  op := projector k Ω
  idem := projector_idempotent _ _
  equivariant := projector_equivariant

theorem line_simple : (line k).rep.IsIrreducible :=
  (line k).simple_iff.mpr (Or.inl rfl)

theorem plane_simple : (plane k).rep.IsIrreducible :=
  (plane k).simple_iff.mpr (Or.inr rfl)

theorem line_ne_plane : line k ≠ plane k := by
  intro h
  have he := (line k).line_rank rfl
  rw [h, (plane k).plane_rank rfl] at he
  contradiction

theorem line_matrix [DecidableEq Ω] (x y : Ω) : LinearMap.toMatrix' (line k).op x y = 1 / 3 := by
  change LinearMap.toMatrix' (1 - projector k Ω) x y = _
  simp [LinearMap.toMatrix'_apply,projector_apply, Pi.single_apply, AlgHom.card, CubicField.degree]

end CubicProjector
end
end Level23.ArtinMotive
