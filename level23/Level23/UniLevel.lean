module
public import Level23.UniSpec
public import Level23.UniCellLevel

/-! The finite adelic level is the product of the local levels, including
all primes of the squarefree conductor. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic.Uniform.Datum
noncomputable section

local instance factUniLevel (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

variable (D : Datum)

abbrev K (v : Place) := @levelP v (D.spec v)

theorem bound_iff (v : Place) (x : F) :
    ‖pv v (qf (D.N : ℚ)⁻¹ * x)‖ ≤ 1 ↔ ‖pv v x‖ ≤ ‖(D.N : localRing v)‖ := by
  rw [map_mul,pv_rat,Rat.cast_inv,Rat.cast_natCast,norm_mul,norm_inv,
    inv_mul_le_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr D.positive.ne')),mul_one]

theorem deep_all (x : F) :
    LevelN.deep D.N x ↔ ∀ v, ‖pv v x‖ ≤ ‖(D.N : localRing v)‖ := by
  rw [LevelN.deep_iff,integral_iff]
  exact forall_congr' (fun v => D.bound_iff v x)

theorem small_iff (v : Place) (x : localRing v) (hx : ‖x‖ ≤ 1) :
    ‖x‖ ≤ ‖(D.N : localRing v)‖ ↔ (prime v ∣ D.N → ‖x‖ < 1) := by
  by_cases hv : prime v ∣ D.N
  · rw [D.norm_at_bad v hv,Padic.norm_p]
    simpa [hv] using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0).symm
  simp [D.norm_at_good v hv,hv,hx]

theorem local_condition (v : Place) (g : G (localRing v)) :
    @condP v (D.spec v) g ↔ (∀ i j, ‖g i j‖ ≤ 1) ∧
      ‖g 1 0‖ ≤ ‖(D.N : localRing v)‖ ∧ ‖g 1 1 - 1‖ ≤ ‖(D.N : localRing v)‖ := by
  refine and_congr_right fun h => ?_
  have h' : ‖g 1 1 - 1‖ ≤ 1 := by
    simpa only [sub_eq_add_neg] using (Padic.nonarchimedean (g 1 1) (-1)).trans
      (max_le (h _ _) (by simp))
  rw [D.small_iff v _ (h _ _),D.small_iff v _ h',← forall_and]
  rfl

theorem cond_all (g : G F) :
    LevelN.cond D.N g ↔ ∀ v, @condP v (D.spec v) (atP v g) := by
  simp only [D.local_condition,LevelN.cond,atP_apply,integral_iff,D.deep_all,map_sub,map_one]
  grind

theorem level_all (g : G F) : g ∈ LevelN.K1 D.N ↔ ∀ v, atP v g ∈ D.K v := by
  change LevelN.cond D.N g ∧ LevelN.cond D.N g⁻¹ ↔ _
  rw [D.cond_all,D.cond_all]
  simp only [K,levelP_iff,map_inv,forall_and]

theorem single_level (v : Place) (k : G (localRing v)) :
    singleP v k ∈ LevelN.K1 D.N ↔ k ∈ D.K v := by
  rw [D.level_all]
  constructor
  · intro h
    simpa only [atP_self] using h v
  · intro h w
    by_cases hw : w = v
    · subst w; rwa [atP_self]
    rw [atP_ne hw]
    exact (D.K w).one_mem

theorem regular (g : G F) : ∀ᶠ v in cofinite, atP v g ∈ D.K v := by
  have he (h : G F) : ∀ᶠ v in cofinite, @condP v (D.spec v) (atP v h) := by
    have hi : ∀ᶠ v in cofinite, ∀ i j, ‖pv v (h i j)‖ ≤ 1 :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_int (h i j)
    filter_upwards [hi,eventually_int (qf (D.N:ℚ)⁻¹ * h 1 0),
      eventually_int (qf (D.N:ℚ)⁻¹ * (h 1 1 - 1))] with v hv h₁ h₂
    rw [D.local_condition]
    rw [D.bound_iff,map_sub,map_one] at h₂
    exact ⟨hv,(D.bound_iff v _).mp h₁,h₂⟩
  filter_upwards [he g,he g⁻¹] with v h h'
  rw [map_inv] at h'
  exact ⟨h,h'⟩

theorem factor (g : G F) :
    ∃ L : List Place, L.Nodup ∧ ∃ k : LevelN.K1 D.N,
      g = (L.map fun v => singleP v (atP v g)).prod * k.val := by
  have hs : {v | atP v g ∉ D.K v}.Finite := D.regular g
  let L := hs.toFinset.toList
  have hn : L.Nodup := hs.toFinset.nodup_toList
  let a := (L.map fun v => singleP v (atP v g)).prod
  have hm : a⁻¹ * g ∈ LevelN.K1 D.N := by
    refine (D.level_all _).mpr ?_
    intro v
    rw [map_mul,map_inv,show a = _ from rfl,atP_product g L hn v]
    split
    · rw [inv_mul_cancel]; exact (D.K v).one_mem
    · rename_i hv
      rw [inv_one,one_mul]
      simpa [L] using hv
  exact ⟨L,hn,⟨_,hm⟩,(mul_inv_cancel_left _ _).symm⟩

end
end Level23.Adelic.Uniform.Datum
