module
public import Level23.PlaceEmbedding
public import Level23.UnitaryEigen

/-! Compact level conditions and splitting of the global level by place. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic
noncomputable section

local instance (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

def condP (v : Place) (g : G (localRing v)) : Prop :=
  (∀ i j, ‖g i j‖ ≤ 1) ∧ ‖g 1 0‖ ≤ ‖(23 : localRing v)‖ ∧
    ‖g 1 1 - 1‖ ≤ ‖(23 : localRing v)‖

theorem deep_all (x : F) : deep x ↔ ∀ v, ‖pv v x‖ ≤ ‖(23 : localRing v)‖ := by
  rw [deep_iff,integral_iff]
  apply forall_congr'
  intro v
  rw [map_mul,pv_rat,Rat.cast_inv,Rat.cast_ofNat,norm_mul,norm_inv,
    inv_mul_le_iff₀ (norm_pos_iff.mpr (by norm_num : (23 : localRing v) ≠ 0)),mul_one]

theorem cond_all (g : G F) : cond g ↔ ∀ v, condP v (atP v g) := by
  simp only [cond,condP,atP_apply,integral_iff,deep_all,map_sub,map_one]
  grind

theorem K1_all (g : G F) :
    g ∈ K1 ↔ ∀ v, condP v (atP v g) ∧ condP v ((atP v g)⁻¹) := by
  change cond g ∧ cond g⁻¹ ↔ _
  rw [cond_all,cond_all]
  simp only [map_inv,forall_and]

def levelP (v : Place) := K1.comap (singleP v)

theorem levelP_iff (v : Place) (g : G (localRing v)) :
    g ∈ levelP v ↔ condP v g ∧ condP v g⁻¹ := by
  change singleP v g ∈ K1 ↔ _
  rw [K1_all]
  constructor
  · intro h
    simpa only [atP_self] using h v
  · intro h w
    by_cases hw : w = v
    · subst w; rwa [atP_self]
    · rw [atP_ne hw]
      simpa using (K1_all 1).mp K1.one_mem w

theorem atP_mem (v : Place) {g : G F} (hg : g ∈ K1) : atP v g ∈ levelP v :=
  (levelP_iff v _).mpr ((K1_all g).mp hg v)

theorem K1_iff_levelP (g : G F) : g ∈ K1 ↔ ∀ v, atP v g ∈ levelP v := by
  simp only [levelP_iff,K1_all]

theorem embedP_real (v : Place) :
    ∀ s ∈ (embedP v).range, ∀ g : G ℝ, Commute s (join g 1) := by
  rintro _ ⟨h,rfl⟩ g
  apply Units.ext
  change paired 1 (singleP v h) * paired g 1 = paired g 1 * paired 1 (singleP v h)
  simp only [paired_mul,one_mul,mul_one]

open Automorphic in
theorem embedP_split (v : Place) (k : K1) :
    ∃ l : K1, inc l ∈ (embedP v).range ∧
      ∀ s ∈ (embedP v).range, Commute s ((inc l)⁻¹ * inc k) := by
  let g := atP v k
  let l : K1 := ⟨singleP v g,atP_mem v k.property⟩
  refine ⟨l,⟨g,rfl⟩,?_⟩
  rintro _ ⟨h,rfl⟩
  rw [← map_inv,← map_mul]
  change Commute (inc (singleP v h)) (inc _)
  apply Commute.map
  apply finite_ext
  intro w
  simp only [map_mul,map_inv]
  by_cases hw : w = v
  · subst w
    simp [l,g,atP_self]
  · simp [atP_ne hw]

theorem embedP_commute {v w : Place} (h : w ≠ v) (g : G (localRing v)) (k : G (localRing w)) :
    Commute (embedP v g) (embedP w k) := by
  change Commute (Automorphic.inc (singleP v g)) (Automorphic.inc (singleP w k))
  apply Commute.map
  apply finite_ext
  intro u
  by_cases hu : u = w
  · subst u; simp only [map_mul,atP_ne h,one_mul,mul_one]
  · simp only [map_mul,atP_ne hu,one_mul,mul_one]

theorem Automorphic.Form.fixedP (B : Automorphic.Form) (v : Place) (g : G (localRing v))
    (hg : g ∈ levelP v) : B.π (embedP v g) B.vector = B.vector :=
  B.vector_spec.level _ (arch_embedP _ _) (by rw [finite_embedP]; exact hg)

end
end Level23.Adelic
