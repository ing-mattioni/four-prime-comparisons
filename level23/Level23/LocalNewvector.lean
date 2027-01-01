module
public import Level23.UnitaryPlaces
public import Level23.PlaceCenter
public import Level23.UnitaryRestriction

/-! Exact local newvector line, including the prime of conductor 23. -/
@[expose] public section
namespace Level23.Adelic.Automorphic
open Form
noncomputable section

variable (v : Place)

theorem local_line (x : petersson.H) (hx : x ∈ petersson.localSpace (embedP v).range) :
    (∀ k ∈ levelP v, petersson.π (embedP v k) x = x) ↔
      ∃ c : ℂ, x = c • petersson.vector := by
  constructor
  · intro h
    apply unique_type
    · intro k
      obtain ⟨l,⟨g,hg⟩,hc⟩ := embedP_split v k
      rw [petersson.scalar_complement _ k l hc x hx,← hg]
      apply h g
      change singleP v g ∈ K1
      have he := congrArg finitePart hg
      change finitePart (join 1 (singleP v g)) = finitePart (join 1 l.val) at he
      rw [finite_join,finite_join] at he
      rw [he]
      exact l.property
    · intro k hp hk
      exact petersson.centralizer_scalar _ _ (fun s hs => embedP_real v s hs k) _
        (petersson.vector_spec.weight k hp hk) x hx
  · rintro ⟨c,rfl⟩ k hk
    rw [map_smul,petersson.fixedP _ _ hk]

theorem fixed_line (x : petersson.localSpace (embedP v).range) :
    (∀ k ∈ levelP v, petersson.restrictedRep (embedP v) k x = x) ↔
      ∃ c : ℂ, x.val = c • petersson.vector := by
  rw [← local_line v x.val x.property]
  exact forall_congr' fun _ => forall_congr' fun _ => Subtype.ext_iff

end
end Level23.Adelic.Automorphic
