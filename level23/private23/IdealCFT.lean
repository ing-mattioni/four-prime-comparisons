import LocalCFT
import Level23.IdelicOrientation

/-!
Descent of the character supplied by CFT along the ideal-class map.
We use its actual principal relation, the product of the local
embeddings in the restricted product, and triviality at complex places.
-/
open NumberField IsDedekindDomain
namespace Level23.Inductor
noncomputable section

local instance (K : Type) [Field K] [NumberField K] (v : HA34.OAI.NumberTheory.Transcendence.Arith.Place K) :
    NormedField (HA34.OAI.NumberTheory.Transcendence.Arith.Place.Completion v) := HA34.OAI.NumberTheory.Transcendence.Arith.Place.instNormedFieldCompletion v
local instance (K : Type) [Field K] [NumberField K] :
    CommGroup (HA34.OAI.NumberTheory.Transcendence.Arith.Idele K) := by unfold HA34.OAI.NumberTheory.Transcendence.Arith.Idele; infer_instance
local instance (K : Type) [Field K] [NumberField K] :
    TopologicalSpace (HA34.OAI.NumberTheory.Transcendence.Arith.Idele K) := by unfold HA34.OAI.NumberTheory.Transcendence.Arith.Idele; infer_instance
local instance (K : Type) [Field K] [NumberField K] :
    IsTopologicalGroup (HA34.OAI.NumberTheory.Transcendence.Arith.Idele K) := by
  let _ : Fact (∀ v : HA34.OAI.NumberTheory.Transcendence.Arith.Place K, IsOpen (HA34.OAI.NumberTheory.Transcendence.Arith.Place.subgroup v : Set (HA34.OAI.NumberTheory.Transcendence.Arith.Place.Completion v)ˣ)) :=
    ⟨fun v => HA34.OAI.NumberTheory.Transcendence.Arith.Place.isOpen_subgroup v⟩
  unfold HA34.OAI.NumberTheory.Transcendence.Arith.Idele
  infer_instance


section
variable {F : Type} [Field F] [NumberField F] (ψ : Hecke F)
abbrev J (F : Type) [Field F] [NumberField F] := HA34.OAI.NumberTheory.Transcendence.Arith.Idele F
abbrev cm (F : Type) [Field F] [NumberField F] : J F →* ClassGroup (𝓞 F) :=
  HA34.OAI.NumberTheory.Transcendence.Arith.Idele.classMap

def raw : J F →* ℂ := B.val.toRingHom.toMonoidHom.comp
  (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toMonoidHom (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.toChar ψ))

theorem raw_continuous : Continuous (raw ψ) := by
  apply continuous_of_continuousAt_one (raw ψ)
  apply continuousAt_def.mpr
  intro N hN
  have hc := HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.isOpen_ker (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.toChar ψ)
  apply Filter.mem_of_superset (hc.mem_nhds (Subgroup.one_mem _))
  intro g hg
  change B.val ((HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toMonoidHom (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.toChar ψ)) g) ∈ N
  rw [show (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toMonoidHom (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.toChar ψ)) g = 1 from hg]
  change (1 : ℂ) ∈ N
  rw [map_one] at hN
  exact mem_of_mem_nhds hN

def coordinate (x : J F) (v : HA34.OAI.NumberTheory.Transcendence.Arith.Place F) : (HA34.OAI.NumberTheory.Transcendence.Arith.Place.Completion v)ˣ := by
  unfold J HA34.OAI.NumberTheory.Transcendence.Arith.Idele at x
  exact x v

theorem raw_single (v : HA34.OAI.NumberTheory.Transcendence.Arith.Place F) (a : (HA34.OAI.NumberTheory.Transcendence.Arith.Place.Completion v)ˣ) :
    raw ψ (HA34.OAI.NumberTheory.Transcendence.Arith.Idele.single v a) = (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toMonoidHom (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component ψ v) a : ℂ) := by
  rfl

variable [IsTotallyComplex F]
    (hu : ∀ v, HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.Unramified ψ v)

include hu in
theorem level_one {x : J F} (h : x ∈ HA34.OAI.NumberTheory.Transcendence.Arith.Idele.level ∅) : raw ψ x = 1 := by
  have hh := (HA34.OAI.NumberTheory.Transcendence.Arith.Idele.hasProd_single x).map (raw ψ) (raw_continuous ψ)
  apply hh.unique
  have h1 : (fun v => raw ψ (HA34.OAI.NumberTheory.Transcendence.Arith.Idele.single v (coordinate x v))) = fun _ => 1 := by
    funext v
    erw [raw_single]
    refine HA34.OAI.NumberTheory.Transcendence.Arith.Place.rec (motive := fun v =>
      (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toMonoidHom (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component ψ v) (coordinate x v) : ℂ) = 1) ?_ ?_ v
    · intro w
      have h := HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inf ψ w (coordinate x (HA34.OAI.NumberTheory.Transcendence.Arith.Place.inf w))
      rw [ite_eq_left (HA34.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.sign_complex (IsTotallyComplex.isComplex w) _)] at h
      exact congrArg B.val h
    · intro w
      have he := (hu w) (coordinate x (HA34.OAI.NumberTheory.Transcendence.Arith.Place.fin w))
        ((HA34.OAI.NumberTheory.Transcendence.Arith.Idele.mem_level.mp h) _ (Set.notMem_empty _))
      exact congrArg B.val he
  erw [Function.comp_def,h1]
  exact hasProd_one

include hu in
theorem ker_le : (cm F).ker ≤ (raw ψ).ker := by
  unfold cm
  rw [HA34.OAI.NumberTheory.Transcendence.Arith.Idele.ker_classMap]
  apply sup_le
  · intro x hx
    exact level_one ψ hu hx
  · rintro _ ⟨x,rfl⟩
    exact congrArg B.val (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.principal ψ x)

omit [IsTotallyComplex F] in
theorem factor {X Y : Type} [Group X] [Group Y] (f : X →* Y)
    (hf : Function.Surjective f) (g : X →* ℂ) (h : f.ker ≤ g.ker) :
    ∃ c : Y →* ℂ, ∀ x, c (f x) = g x := by
  choose r hr using hf
  have he {x y : X} (hxy : f x = f y) : g x = g y := by
    have hg : g (x⁻¹*y) = 1 := h (by
      change f (x⁻¹*y) = 1
      rw [map_mul,map_inv,hxy,inv_mul_cancel])
    calc
      _ = g x * g (x⁻¹*y) := by rw [hg,mul_one]
      _ = g y := by rw [← map_mul,mul_inv_cancel_left]
  refine ⟨⟨⟨fun y => g (r y),?_⟩,?_⟩,fun x => he (hr _)⟩
  · exact (he ((hr 1).trans (map_one f).symm)).trans (map_one g)
  · intro x y
    exact (he ((hr (x*y)).trans (by rw [map_mul,hr,hr] : x*y = f (r x * r y)))).trans (map_mul g _ _)

include hu in
theorem class_euler :
    ∃ c : ClassGroup (𝓞 F) →* ℂ, ∀ v : Idelic.Place F,
      c (ClassGroup.mk0 (Idelic.prime F v)) = (HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler ψ v : ℂ) := by
  obtain ⟨c,hc⟩ := factor (cm F) HA34.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_surjective (raw ψ) (ker_le ψ hu)
  refine ⟨c,fun v => ?_⟩
  have h := hc (HA34.OAI.NumberTheory.Transcendence.Arith.Idele.single (HA34.OAI.NumberTheory.Transcendence.Arith.Place.fin v) (HA34.OAI.NumberTheory.Transcendence.Arith.FinPlace.uniformizer v))
  unfold cm at h
  erw [HA34.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_single, HA34.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer, zpow_one,
    raw_single, ← HA34.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.Unramified.euler_eq (hu v)] at h
  exact h

end
end
end Level23.Inductor
