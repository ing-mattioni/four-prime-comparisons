module
public import Level23.PSAdmissible
public import Level23.PSHilbert

/-! Compact averaging in the smooth model is a finite sum. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic.Principal.Param
noncomputable section

variable {v : Place} (P : Param v)

theorem translate_lc (f : P.smooth) :
    IsLocallyConstant (fun x : Mat v => P.translate x f) := by
  obtain ⟨U,hU,hf⟩ := P.smooth_open f
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hc : Continuous (fun y : Mat v => x⁻¹ * y) :=
    continuous_const.mul continuous_id
  have h : Tendsto (fun y : Mat v => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    simpa using hc.tendsto x
  filter_upwards [h.eventually (hU.mem_nhds U.one_mem)] with y hy
  have he : P.translate (x⁻¹ * y) f = f := Subtype.ext (funext fun g => hf g _ hy)
  change P.translate y f = P.translate x f
  exact (by rw [← P.translate_mul,mul_inv_cancel_left] : P.translate x
    (P.translate (x⁻¹ * y) f) = P.translate y f).symm.trans (congrArg (P.translate x) he)

theorem orbit_sum (U : Subgroup (Mat v)) (hc : IsCompact (U : Set (Mat v))) (f : P.smooth) :
    ∃ s : Finset P.smooth, s.Nonempty ∧ (∀ t ∈ s, ∃ k ∈ U, P.translate k f = t) ∧
      (∑ t ∈ s, t) ∈ P.invariants U := by
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp hc
  have hf : (Set.range fun k : U => P.translate k.val f).Finite :=
    ((P.translate_lc f).comp_continuous continuous_subtype_val).range_finite
  let s := hf.toFinset
  have hs (x : P.smooth) : x ∈ s ↔ ∃ k : U, P.translate k.val f = x := hf.mem_toFinset
  have hm (x : P.smooth) (hx : x ∈ s) (k : Mat v) (hk : k ∈ U) :
      P.translate k x ∈ s := by
    obtain ⟨l,rfl⟩ := (hs x).mp hx
    exact (hs _).mpr ⟨⟨k*l.val,U.mul_mem hk l.property⟩,P.translate_mul k _ _⟩
  refine ⟨s,⟨_,(hs _).mpr ⟨1,rfl⟩⟩,?_,?_⟩
  · intro x hx
    obtain ⟨k,rfl⟩ := (hs x).mp hx
    exact ⟨_,k.property,rfl⟩
  intro g k hk
  suffices he : P.translate k (∑ t ∈ s, t) = ∑ t ∈ s, t from
    congrArg (fun h : P.smooth => h.val g) he
  rw [map_sum]
  refine Finset.sum_bij' (fun x _ => P.translate k x) (fun x _ => P.translate k⁻¹ x)
    (fun x hx => hm _ hx _ hk) (fun x hx => hm _ hx _ (U.inv_mem hk))
    (fun _ _ => ?_) (fun _ _ => ?_) (fun _ _ => rfl)
  · rw [← P.translate_mul,inv_mul_cancel,P.translate_one]
  · rw [← P.translate_mul,mul_inv_cancel,P.translate_one]

theorem seed_fixed (k : Mat v) (hk : k ∈ levelP v) : P.translate k P.seed = P.seed :=
  Subtype.ext (funext fun g => P.standard_right g k hk)

end
end Level23.Adelic.Principal.Param
