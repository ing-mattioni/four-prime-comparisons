module
public import Level23.HeckeOrbitCoset
public import Level23.AdelicTopology
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
The double coset operator as an actual Haar integral with the level
subgroup normalized to have measure one.
-/
@[expose] public section
open NumberField MeasureTheory OMA.P_mo_398280_R1_H4 OMA.Mo131814
open scoped MatrixGroups Classical Topology
namespace Level23.Adelic.Orbit
noncomputable section

scoped instance : MeasurableSpace (G F) := borel (G F)
scoped instance : BorelSpace (G F) := ⟨rfl⟩

def compactLevel : TopologicalSpace.PositiveCompacts (G F) :=
  ⟨⟨K1, level_compact⟩, 1, mem_interior_iff_mem_nhds.mpr (K1_open.mem_nhds K1.one_mem)⟩

def normalized : Measure (G F) := Measure.haarMeasure compactLevel

instance : normalized.IsHaarMeasure := by unfold normalized; infer_instance

theorem normalized_level : normalized K1 = 1 :=
  Measure.haarMeasure_self (K₀ := compactLevel)

variable (p : ℕ) (hp : p.Prime)

def support : Set (G F) :=
  DoubleCoset.doubleCoset (finiteRep p hp (base p hp).val)⁻¹ K1 K1

def coset (i : HeckeIndices p) : Set (G F) :=
  (finiteRep p hp i.val * ·) ⁻¹' (K1 : Set (G F))

theorem coset_open (i : HeckeIndices p) : IsOpen (coset p hp i) :=
  K1_open.preimage (continuous_const.mul continuous_id)

theorem disjoint_cosets {i j : HeckeIndices p} (h : i ≠ j) :
    Disjoint (coset p hp i) (coset p hp j) := by
  refine Set.disjoint_left.mpr fun x hi hj => h (Subtype.ext (distinct p hp ?_))
  change finiteRep p hp i.val * x ∈ K1 at hi
  change finiteRep p hp j.val * x ∈ K1 at hj
  convert K1.mul_mem hi (K1.inv_mem hj) using 1
  group

theorem support_eq : support p hp = ⋃ i, coset p hp i := by
  ext x
  rw [support,double_coset, Set.mem_iUnion]
  constructor
  · exact fun h => h.exists
  · rintro ⟨i,hi⟩
    exact ⟨i,hi,fun j hj => by
      by_contra hn
      exact Set.disjoint_left.mp (disjoint_cosets p hp hn) hj hi⟩

theorem haar_coset (i : HeckeIndices p) : normalized (coset p hp i) = 1 := by
  unfold coset
  rw [measure_preimage_mul]
  exact normalized_level

theorem haar_convolution (φ : G A → ℂ)
    (hφ : ∀ x k, arch k = 1 → finitePart k ∈ K1 → φ (x * k) = φ x) (x : G A) :
    (∫ y in support p hp, φ (x * join 1 y) ∂normalized) = convolution p hp φ x := by
  let f (y : G F) := φ (x * join 1 y)
  have he (i : HeckeIndices p) : Set.EqOn f (fun _ => φ (x * fixedShift p hp i))
      (coset p hp i) := by
    intro y hy
    let m := (fixedShift p hp i)⁻¹ * join 1 y
    have e : x * join 1 y = x * fixedShift p hp i * m := by unfold m; group
    unfold f
    rw [e]
    apply hφ
    · simp [m,fixedShift]
    · change finiteRep p hp i.val * y ∈ K1 at hy
      simpa [m,fixedShift] using hy
  have hm (i : HeckeIndices p) := (coset_open p hp i).measurableSet
  have hi (i : HeckeIndices p) : IntegrableOn f (coset p hp i) normalized := by
    rw [integrableOn_congr_fun (he i) (hm i)]
    exact integrableOn_const (by rw [haar_coset]; simp)
  change (∫ y in support p hp, f y ∂normalized) = _
  rw [support_eq,integral_iUnion_fintype hm (fun _ _ h => disjoint_cosets p hp h) hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [setIntegral_congr_fun (hm i) (he i),setIntegral_const]
  simp [Measure.real,haar_coset]

theorem haar_eigen (x : G A) :
    (∫ y in support p hp, lift (x * join 1 y) ∂normalized) =
      (Real.sqrt p : ℂ) * ((@rootCount p ⟨hp⟩ : ℂ) - 1) * lift x := by
  rw [haar_convolution p hp lift right,root_count_convolution]

end
end Level23.Adelic.Orbit
