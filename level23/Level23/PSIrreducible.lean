module
public import Level23.PSLevelSum
public import Level23.PSAction

/-! Algebraic simplicity of the smooth principal series. A nonzero
invariant subspace contains a nonzero average over the level and hence
the distinguished vector. No closure assumption on the subspace is used. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical
namespace Level23.Adelic.Principal.Param
noncomputable section

variable {v : Place} (P : Param v)

theorem seed_total (W : Submodule ℂ P.smooth) (hw : ∀ g, P.translate g P.seed ∈ W) :
    W = ⊤ := by
  have he : P.smooth ≤ W.map P.smooth.subtype := by
    apply le_trans P.standard_cyclic.ge
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact ⟨_,hw g,rfl⟩
  apply top_unique
  intro f _
  obtain ⟨g,hg,h⟩ := he f.property
  rwa [← show g = f from Subtype.ext h]

theorem seed_detects (f : P.smooth) (hf : f ≠ 0) :
    ∃ g, P.pair P.seed (P.translate g f) ≠ 0 := by
  by_contra! h
  let W : Submodule ℂ P.smooth :=
    { carrier := {t | P.pair t f = 0}
      zero_mem' := by simp [← P.inner_embed]
      add_mem' := fun {x y} hx hy => by
        change P.pair x f = 0 at hx
        change P.pair y f = 0 at hy
        exact (P.pair_add x y f).trans (by rw [hx,hy,zero_add])
      smul_mem' := fun c {x} hx => by
        change P.pair x f = 0 at hx
        exact (P.pair_smul x f c).trans (by rw [hx,mul_zero]) }
  have he : W = ⊤ := by
    apply P.seed_total
    intro g
    change P.pair (P.translate g P.seed) f = 0
    rw [← P.invariant _ _ g⁻¹,← P.translate_mul,inv_mul_cancel,P.translate_one,h]
  have hz : P.pair f f = 0 := (show f ∈ W by rw [he]; exact Submodule.mem_top)
  have hp := P.pair_pos f hf
  rw [hz] at hp
  exact lt_irrefl _ hp

theorem smooth_irreducible (W : Submodule ℂ P.smooth)
    (hw : ∀ g, ∀ f ∈ W, P.translate g f ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hn : W = ⊥
  · exact Or.inl hn
  right
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨g,hg⟩ := P.seed_detects f hf'
  obtain ⟨s,hs,hs',hsu⟩ := P.orbit_sum (levelP v) (levelP_compact v) (P.translate g f)
  let a := ∑ x ∈ s, x
  have ha : a ∈ W := by
    apply W.sum_mem
    intro t ht
    obtain ⟨k,_,rfl⟩ := hs' t ht
    exact hw k _ (hw g _ hf)
  have hp : P.pair P.seed a = s.card * P.pair P.seed (P.translate g f) := by
    calc
      _ = ∑ x ∈ s, P.pair P.seed x := by
        unfold a
        simp_rw [← P.inner_embed]
        rw [map_sum,inner_sum]
      _ = ∑ _x ∈ s, P.pair P.seed (P.translate g f) := by
        apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨k,hk,rfl⟩ := hs' x hx
        simpa only [P.seed_fixed _ hk] using P.invariant P.seed (P.translate g f) k
      _ = _ := by simp
  have he : a = a.val 1 • P.seed :=
    Subtype.ext (funext fun x => P.fixed_unique _ a.property hsu x)
  have hnz : a.val 1 ≠ 0 := by
    intro hz
    have ha0 : a = 0 := he.trans (by rw [hz,zero_smul])
    rw [ha0,← P.inner_embed,map_zero,inner_zero_right] at hp
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hs.card_pos.ne') hg) hp.symm
  have hseed : P.seed ∈ W := by
    have h := W.smul_mem (a.val 1)⁻¹ (show a.val 1 • P.seed ∈ W by rwa [← he])
    rw [smul_smul,inv_mul_cancel₀ hnz,one_smul] at h
    exact h
  exact P.seed_total W (fun k => hw k _ hseed)

end
end Level23.Adelic.Principal.Param
