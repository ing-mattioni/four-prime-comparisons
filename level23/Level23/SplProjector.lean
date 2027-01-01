module
public import Level23.SplParameter

/-! A distinguished projector for each slope, including infinity.
Other idempotents with the same image need not coincide with this one. -/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open LineB.Corner
variable {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K]

def clip : Shape k → Module.End k (Blocks k)
  | .constants => {
      toFun := fun x => ((x.1.1,0),(0,0))
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  | .alternating => {
      toFun := fun x => ((0,x.1.2),(0,0))
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  | .plane none => (graph none).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))
  | .plane (some t) => (graph (some t)).comp ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))

omit [CharZero k] in
theorem clip_commutes (d : Shape k) (s : S) (x : Blocks k) :
    clip d (diagonal k s x) = diagonal k s (clip d x) := by
  rcases d with _|_|(_|t) <;> simp [clip,diagonal,graph]

omit [CharZero k] in
theorem clipped (d : Shape k) (x : Blocks k) : clip d (clip d x) = clip d x := by
  rcases d with _|_|(_|t) <;> rfl

variable (m : Parameter)

def projector (d : Shape k) : Module.End k (Ω m → k) :=
  (assemble m k).toLinearMap.comp ((clip d).comp (decompose m k).toLinearMap)

theorem project_eval (d : Shape k) (f : Ω m → k) :
    projector m d f = assemble m k (clip d (decompose m k f)) := rfl

theorem project_idem (d : Shape k) : IsIdempotentElem (projector m d) := by
  apply LinearMap.ext
  intro f
  change projector m d (projector m d f) = projector m d f
  rw [project_eval,project_eval,decompose,LinearEquiv.symm_apply_apply,clipped]

theorem project_commutes (d : Shape k) (c : Absolute) : Commute (projector m d) (H m k c) := by
  apply LinearMap.ext
  intro f
  change projector m d (H m k c f) = H m k c (projector m d f)
  rw [project_eval,project_eval,decompose_action,clip_commutes,assemble_action]

theorem project_image (d : Shape k) :
    LinearMap.range (projector m d) = (locus m d).toSubmodule := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    rw [project_eval]
    rcases d with _|_|(_|t) <;> exact ⟨_,rfl⟩
  intro f hf
  refine ⟨f,?_⟩
  rw [project_eval,← LinearEquiv.eq_symm_apply]
  rcases d with _|_|q
  · obtain ⟨a,ha⟩ := (mem_constant m _).mp hf
    change clip _ (decompose m k f) = decompose m k f
    rw [ha]
    rfl
  · obtain ⟨a,ha⟩ := (mem_alternating m _).mp hf
    change clip _ (decompose m k f) = decompose m k f
    rw [ha]
    rfl
  · obtain ⟨v,hv⟩ := (mem_graph m q _).mp hf
    change clip _ (decompose m k f) = decompose m k f
    rw [hv]
    cases q <;> rfl

abbrev Cycle (k : Type) [Field k] := Piece (gal m) k

def preferred (d : Shape k) : Cycle m k where
  p := LinearMap.toMatrixAlgEquiv' (projector m d)
  idem := (project_idem m d).map LinearMap.toMatrixAlgEquiv'
  equivariant c := (project_commutes m d c).map LinearMap.toMatrixAlgEquiv'

theorem preferred_op (d : Shape k) : (preferred m d).op = projector m d :=
  Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' _

theorem preferred_part (d : Shape k) : (preferred m d).part = locus m d := by
  apply Subrepresentation.toSubmodule_injective
  change LinearMap.range (preferred m d).op = _
  rw [preferred_op,project_image]

theorem preferred_simple (d : Shape k) : (preferred m d).Simple := by
  rw [← Piece.irreducible,Piece.rep,preferred_part]
  exact locus_simple m d

theorem projector_natural (ι : k →+* K) (d : Shape k) (f : Ω m → k) :
    ι ∘ projector m d f = projector m (d.extend ι) (ι ∘ f) := by
  rw [project_eval,project_eval,assemble_natural,decompose_natural]
  apply congrArg
  rcases d with _|_|(_|t) <;>
    simp [clip,Shape.extend,extendBlock,graph,funext_iff,Function.comp_def]

theorem preferred_extend (ι : k →+* K) (d : Shape k) :
    (preferred m d).extend ι = preferred m (d.extend ι) := by
  apply Piece.ext
  apply Matrix.toLinAlgEquiv'.injective
  change ((preferred m d).extend ι).op = (preferred m (d.extend ι)).op
  apply (Pi.basisFun K (Ω m)).ext
  intro i
  have he := (preferred m d).extend_op ι (Pi.single i 1)
  rw [preferred_op,projector_natural] at he
  have hh : ι ∘ Pi.single i (1:k) = Pi.single i 1 := by
    funext j
    simp [Pi.single_apply,apply_ite]
  rw [hh] at he
  rw [Pi.basisFun_apply,preferred_op]
  exact he.symm

end
end Level23.Artin.CubicFamily.Split
