module

public import Level23.DescentNil
public import Level23.HZeroRealizationImage
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
Projectors on an object in a pseudoabelian category. Lifting a complete
orthogonal system gives an actual biproduct in the source category. With
binary biproducts we identify indecomposability with the idempotent test.
-/
@[expose] public section
open CategoryTheory CategoryTheory.Limits
namespace Level23.LineB.Descent

variable {C I : Type*} [Category* C] [Preadditive C] {X Y Z : C}

theorem mixed_zero (i : Y ⟶ X) (r : X ⟶ Y) (j : Z ⟶ X) (s : X ⟶ Z)
    (hi : i ≫ r = 𝟙 Y) (hj : j ≫ s = 𝟙 Z)
    (h : (r ≫ i) ≫ (s ≫ j) = 0) : i ≫ s = 0 := by
  have he := congrArg (fun t => i ≫ t ≫ s) h
  simp only [Category.assoc,hj,Category.comp_id,comp_zero,zero_comp] at he
  rwa [← Category.assoc, hi, Category.id_comp] at he

theorem zero_summand (i : Y ⟶ X) (r : X ⟶ Y) (hi : i ≫ r = 𝟙 Y) :
    IsZero Y ↔ r ≫ i = 0 := by
  constructor
  · intro h
    rw [h.eq_of_src i 0,comp_zero]
  · intro h
    rw [IsZero.iff_id_eq_zero,← hi]
    have he := congrArg (fun t => i ≫ t ≫ r) h
    simpa only [Category.assoc,hi,Category.comp_id,comp_zero,zero_comp] using he

section
variable [IsIdempotentComplete C] [Fintype I]

/-- Every complete system is split on the given object, even without
assuming biproducts for arbitrary families in the category. -/
theorem split_system (a : I → End X) (ha : CompleteOrthogonalIdempotents a) :
    ∃ (Y : I → C) (i : ∀ t, Y t ⟶ X) (r : ∀ t, X ⟶ Y t)
        (b : Bicone Y), b.pt = X ∧ Nonempty b.IsBilimit ∧
        (∀ t, i t ≫ r t = 𝟙 _) ∧ (∀ t, r t ≫ i t = (a t).asHom) ∧
        (∀ t, IsZero (Y t) ↔ a t = 0) := by
  classical
  have hs (t) := IsIdempotentComplete.idempotents_split X (a t).asHom
    (congrArg End.asHom (ha.idem t).eq)
  choose Y i r hi hr using hs
  have cross (u v) (hne : u ≠ v) : i u ≫ r v = 0 := by
    apply mixed_zero (i u) (r u) (i v) (r v) (hi u) (hi v)
    rw [hr,hr]
    exact congrArg End.asHom (ha.ortho hne.symm)
  let b : Bicone Y := {
    pt := X
    π := r
    ι := i
    ι_π u v := by
      split
      · subst v
        exact hi u
      · exact cross _ _ ‹_› }
  have total : ∑ t, b.π t ≫ b.ι t = 𝟙 b.pt := by
    change ∑ t, r t ≫ i t = 𝟙 X
    simp only [hr,← End.sum_asHom,ha.complete,End.one_asHom]
  refine ⟨Y,i,r,b,rfl,⟨isBilimitOfTotal b total⟩,hi,hr,fun t => ?_⟩
  rw [zero_summand (i t) (r t) (hi t),hr]
  exact ⟨fun h => End.ext h, fun h => h ▸ rfl⟩

/-- Descend nonzero summands and the direct-sum structure, preserving the
zero indices as well. This does not assume simplicity of the source. -/
theorem descend_summands {S : Type*} [Ring S] (T : End X →+* S) (hn : NilKernel T)
    (p : I → S) (hp : CompleteOrthogonalIdempotents p) (hr : ∀ t, ∃ q, T q = p t) :
    ∃ (Y : I → C) (i : ∀ t, Y t ⟶ X) (r : ∀ t, X ⟶ Y t)
        (b : Bicone Y), b.pt = X ∧ Nonempty b.IsBilimit ∧
        (∀ t, i t ≫ r t = 𝟙 _) ∧ (∀ t, T (.of (r t ≫ i t)) = p t) ∧
        CompleteOrthogonalIdempotents (fun t => End.of (r t ≫ i t)) ∧
        (∀ t, IsZero (Y t) ↔ p t = 0) := by
  obtain ⟨a,ha,hm,hz,_⟩ := lift_system T hn hp hr
  obtain ⟨Y,i,r,b,hb,hb',hi,hr',hz'⟩ := split_system a ha
  refine ⟨Y,i,r,b,hb,hb',hi,fun t => ?_,?_,fun t => (hz' t).trans (hz t)⟩
  · rw [hr']
    exact hm t
  · have he : (fun t => End.of (r t ≫ i t)) = a := funext (fun t => End.ext (hr' t))
    rw [he]
    exact ha

end

section
variable [HasBinaryBiproducts C]

omit [HasBinaryBiproducts C] in
theorem trivial_of_simple [IsIdempotentComplete C] [Simple X] (q : End X)
    (hq : IsIdempotentElem q) : q = 0 ∨ q = 1 :=
  (simple_projector q.asHom (congrArg End.asHom hq.eq)).imp End.ext End.ext

theorem trivial_of_indecomposable [IsIdempotentComplete C] (h : Indecomposable X)
    (q : End X) (hq : IsIdempotentElem q) : q = 0 ∨ q = 1 := by
  obtain ⟨Y,i,r,hi,hr⟩ := IsIdempotentComplete.idempotents_split X q.asHom
    (congrArg End.asHom hq.eq)
  obtain ⟨Z,j,s,hj,hs⟩ := IsIdempotentComplete.idempotents_split X (𝟙 X - q.asHom)
    (Idempotents.idem_of_id_sub_idem _ (congrArg End.asHom hq.eq))
  have hq' := show q.asHom ≫ q.asHom = q.asHom from congrArg End.asHom hq.eq
  have h₁ := mixed_zero i r j s hi hj (by
    rw [hr,hs,Preadditive.comp_sub,Category.comp_id,hq',sub_self])
  have h₂ := mixed_zero j s i r hj hi (by
    rw [hr,hs,Preadditive.sub_comp,Category.id_comp,hq',sub_self])
  let e : X ≅ Y ⊞ Z := {
    hom := biprod.lift r s
    inv := biprod.desc i j
    hom_inv_id := by rw [biprod.lift_desc,hr,hs,add_sub_cancel]
    inv_hom_id := by ext <;> simp [hi,hj,h₁,h₂] }
  rcases h.2 Y Z e with hy|hz
  · left
    apply End.ext
    rw [← hr,(zero_summand i r hi).mp hy]
    rfl
  · right
    apply End.ext
    exact (sub_eq_zero.mp (hs.symm.trans ((zero_summand j s hj).mp hz))).symm

theorem indecomposable_of_trivial (h : ¬ IsZero X)
    (hp : ∀ q : End X, IsIdempotentElem q → q = 0 ∨ q = 1) : Indecomposable X := by
  refine ⟨h,fun Y Z e => ?_⟩
  let i : Y ⟶ X := biprod.inl ≫ e.inv
  let r : X ⟶ Y := e.hom ≫ biprod.fst
  have hi : i ≫ r = 𝟙 Y := by simp [i,r]
  let q : End X := .of (r ≫ i)
  have hq : IsIdempotentElem q := by
    change q * q = q
    apply End.ext
    change (r ≫ i) ≫ r ≫ i = _
    rw [Category.assoc,← Category.assoc i,hi,Category.id_comp]
  rcases hp q hq with h₀|h₁
  · exact .inl ((zero_summand i r hi).mpr (congrArg End.asHom h₀))
  · right
    rw [← Biprod.isIso_inl_iff_isZero,biprod.isIso_inl_iff_id_eq_fst_comp_inl]
    have he : r ≫ i = 𝟙 X := congrArg End.asHom h₁
    have hh := congrArg (fun t => e.inv ≫ t ≫ e.hom) he.symm
    simpa [r,i] using hh

end
end Level23.LineB.Descent
