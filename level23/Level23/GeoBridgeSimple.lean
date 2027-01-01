module
public import Level23.GeoBridgeCorner

/-! Equivalence of the primitive-correspondence criterion and the
simple-image condition on finite G-sets. The inclusion of the image
is allowed to have any rank and the action need not be transitive. -/
@[expose] public section
open Level23.ArtinMotive
namespace Level23.LineB.Corner
noncomputable section

variable {G X k : Type*} [Group G] [Field k]
section
variable {V : Type*} [AddCommGroup V] [Module k V]
    {a : G → Module.End k V} {p : Module.End k V}

theorem fix_image {q : Module.End k V} (hq : IsIdempotentElem q)
    {x : V} (hx : x ∈ LinearMap.range q) : q x = x := by
  obtain ⟨y,rfl⟩ := hx
  exact LinearMap.congr_fun hq.eq y

theorem image_le {q : Module.End k V} (h : p * q = q) :
    LinearMap.range q ≤ LinearMap.range p := by
  rintro _ ⟨x,rfl⟩
  exact ⟨q x,LinearMap.congr_fun h x⟩

omit [Group G] in
theorem image_invariant {q : Module.End k V} (h : ∀ g, Commute q (a g)) :
    ∀ g, ∀ x ∈ LinearMap.range q, a g x ∈ LinearMap.range q := by
  rintro g _ ⟨x,rfl⟩
  exact ⟨a g x,LinearMap.congr_fun (h g).eq x⟩

omit [Group G] in
theorem primitive_of_part (hs : SimplePart a (LinearMap.range p)) : Primitive a p := by
  refine ⟨fun h => hs.1 (LinearMap.range_eq_bot.mpr h),?_⟩
  intro q hq he hl hr
  rcases hs.2 _ (image_le hl) (image_invariant he) with h|h
  · exact .inl (LinearMap.range_eq_bot.mp h)
  right
  apply LinearMap.ext
  intro x
  have hx : p x ∈ LinearMap.range q := by rw [h]; exact ⟨x,rfl⟩
  exact (LinearMap.congr_fun hr x).symm.trans (fix_image hq hx)

end

variable [Fintype X] {σ : G →* Equiv.Perm X}

theorem simple_iff [CharZero k] (p : Module.End k (X → k)) (hp : IsIdempotentElem p)
    (he : ∀ g, Commute p (hZero k σ g)) :
    SimplePart (hZero k σ) (LinearMap.range p) ↔ Primitive (hZero k σ) p := by
  refine ⟨primitive_of_part,fun hr => ⟨mt LinearMap.range_eq_bot.mp hr.1,?_⟩⟩
  intro W hw hs
  let V : Subrepresentation (hZero k σ) := ⟨W,hs⟩
  obtain ⟨t,ht,hrange,hc⟩ := Descent.finite_image_splitting V
  change LinearMap.range t = W at hrange
  have hpt : p * t = t := by
    apply LinearMap.ext
    intro x
    exact fix_image hp (hw (hrange ▸ (show t x ∈ LinearMap.range t from ⟨x,rfl⟩)))
  have htq : IsIdempotentElem (t * p) := by
    change t * p * (t * p) = t * p
    rw [mul_assoc,← mul_assoc p,hpt,← mul_assoc,ht.eq]
  have hq : LinearMap.range (t * p) = W := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x,rfl⟩
      rw [← hrange]
      exact ⟨p x,rfl⟩
    intro x hx
    refine ⟨x,?_⟩
    change t (p x) = x
    rw [fix_image hp (hw hx)]
    exact fix_image ht (hrange.symm ▸ hx)
  rcases hr.2 (t*p) htq (fun g => (hc g).mul_left (he g))
    (by rw [← mul_assoc,hpt]) (by rw [mul_assoc,hp.eq]) with h|h
  · exact .inl (hq.symm.trans (LinearMap.range_eq_bot.mpr h))
  right
  rw [← hq,h]

end
end Level23.LineB.Corner
