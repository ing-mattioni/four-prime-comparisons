module
public import Level23.SplProjection

/-! The two lines and the projective line of standard planes inside
the actual geometric functions. The parameter none denotes infinity. -/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open Representation
inductive Shape (k : Type)
  | constants | alternating | plane (q : Option k)
deriving DecidableEq

variable {k : Type} [Field k] [CharZero k]

def graph (q : Option k) : Plane k →ₗ[k] Blocks k :=
  match q with
  | none => { toFun := fun x => ((0,0),(0,x)), map_add' := by intros; simp,
               map_smul' := by intros; simp }
  | some t => { toFun := fun x => ((0,0),(x,t • x)), map_add' := by intros; simp [smul_add],
                 map_smul' := by intros; simp [smul_smul,mul_comm] }

omit [CharZero k] in
theorem graph_injective (q : Option k) : Function.Injective (graph q) := by
  intro x y he
  cases q with
  | none => exact congrArg (fun z : Blocks k => z.2.2) he
  | some _ => exact congrArg (fun z : Blocks k => z.2.1) he

variable (m : Parameter)

def constantMap (k : Type) [Field k] [CharZero k] :
    IntertwiningMap (trivialR k) (H m k) where
  toLinearMap := (assemble m k).toLinearMap.comp (LinearMap.inl _ _ _ |>.comp (LinearMap.inl _ _ _))
  isIntertwining' c := by
    apply LinearMap.ext
    intro x
    change assemble m k ((x,0),(0,0)) = H m k c (assemble m k ((x,0),(0,0)))
    rw [← assemble_action]
    simp [diagonal]

def alternatingMap (k : Type) [Field k] [CharZero k] :
    IntertwiningMap (alt m k) (H m k) where
  toLinearMap := (assemble m k).toLinearMap.comp (LinearMap.inl _ _ _ |>.comp (LinearMap.inr _ _ _))
  isIntertwining' c := by
    apply LinearMap.ext
    intro x
    change assemble m k ((0,sg k (onto m c) * x),(0,0)) =
      H m k c (assemble m k ((0,x),(0,0)))
    rw [← assemble_action]
    simp [diagonal]

def graphMap (q : Option k) : IntertwiningMap (standard m k) (H m k) where
  toLinearMap := (assemble m k).toLinearMap.comp (graph q)
  isIntertwining' c := by
    apply LinearMap.ext
    intro x
    change assemble m k (graph q (st k (onto m c) x)) = H m k c (assemble m k (graph q x))
    rw [← assemble_action]
    cases q <;> simp [graph,diagonal]

def locus : Shape k → Sub m k
  | .constants => (constantMap m k).range
  | .alternating => (alternatingMap m k).range
  | .plane q => (graphMap m q).range

theorem mem_constant (x : Ω m → k) : x ∈ locus m (.constants : Shape k) ↔
    ∃ a : k, decompose m k x = ((a,0),(0,0)) := by
  exact exists_congr fun _ => eq_comm.trans (LinearEquiv.symm_apply_eq (assemble m k)).symm

theorem mem_alternating (x : Ω m → k) : x ∈ locus m (.alternating : Shape k) ↔
    ∃ a : k, decompose m k x = ((0,a),(0,0)) := by
  exact exists_congr fun _ => eq_comm.trans (LinearEquiv.symm_apply_eq (assemble m k)).symm

theorem mem_graph (q : Option k) (x : Ω m → k) :
    x ∈ locus m (.plane q) ↔ ∃ v, decompose m k x = graph q v := by
  exact exists_congr fun _ => eq_comm.trans (LinearEquiv.symm_apply_eq (assemble m k)).symm

omit [CharZero k] in
def rangeEquiv {U V : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    {ρ : Representation k Absolute U} {τ : Representation k Absolute V}
    (f : IntertwiningMap ρ τ) (hf : Function.Injective f) : ρ.Equiv f.range.toRepresentation :=
  .mk (LinearEquiv.ofInjective f.toLinearMap hf) fun g =>
    LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (f.isIntertwining' g) x)

def constantEquiv (k : Type) [Field k] [CharZero k] :
    (locus m (.constants : Shape k)).toRepresentation.Equiv (trivialR k) :=
  (rangeEquiv (constantMap m k) (fun _ _ h => congrArg (fun z : Blocks k => z.1.1)
    ((assemble m k).injective h))).symm

def alternatingEquiv (k : Type) [Field k] [CharZero k] :
    (locus m (.alternating : Shape k)).toRepresentation.Equiv (alt m k) :=
  (rangeEquiv (alternatingMap m k) (fun _ _ h => congrArg (fun z : Blocks k => z.1.2)
    ((assemble m k).injective h))).symm

def graphEquiv (q : Option k) :
    (locus m (.plane q)).toRepresentation.Equiv (standard m k) :=
  (rangeEquiv (graphMap m q) ((assemble m k).injective.comp (graph_injective q))).symm

theorem locus_simple (d : Shape k) : (locus m d).toRepresentation.IsIrreducible := by
  cases d with
  | constants => exact (ArtinMotive.CubicProjector.equiv_simple (constantEquiv m k)).mpr (one_simple k _)
  | alternating => exact (ArtinMotive.CubicProjector.equiv_simple (alternatingEquiv m k)).mpr (one_simple k _)
  | plane q => exact (ArtinMotive.CubicProjector.equiv_simple (graphEquiv m q)).mpr (standard_simple m k)

def Shape.degree : Shape k → ℕ
  | .constants | .alternating => 1
  | .plane _ => 2

theorem locus_rank (d : Shape k) : Module.finrank k (locus m d).toSubmodule = d.degree := by
  cases d with
  | constants => exact (constantEquiv m k).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
  | alternating => exact (alternatingEquiv m k).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
  | plane q => exact (graphEquiv m q).toLinearEquiv.finrank_eq.trans (plane_rank k)

end
end Level23.Artin.CubicFamily.Split
