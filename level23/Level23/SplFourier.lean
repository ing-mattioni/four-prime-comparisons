module
public import Level23.SplBlocks
public import Level23.SplPoints

/-! Regular coordinates of geometric functions. Both directions commute
with the absolute Galois action and with extension of scalars. -/
@[expose] public section
open scoped Classical
namespace Level23.Artin.CubicFamily.Split
noncomputable section
open ArtinMotive
variable (m : Parameter) (k : Type) [Field k] [CharZero k]

abbrev H := hZero k (gal m)
abbrev Sub := Subrepresentation (H m k)

def assemble : Blocks k ≃ₗ[k] (Ω m → k) :=
  (fourier k).trans
    { toFun := fun f => f ∘ (point m).symm
      invFun := fun f => f ∘ point m
      left_inv := fun f => funext fun _ => congrArg f ((point m).symm_apply_apply _)
      right_inv := fun f => funext fun _ => congrArg f ((point m).apply_symm_apply _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

abbrev decompose := (assemble m k).symm

theorem at_point (x : Blocks k) (s : S) :
    assemble m k x (point m s) = synthesis k x s :=
  congrArg (synthesis k x) ((point m).symm_apply_apply s)

theorem assemble_action (c : Absolute) (x : Blocks k) :
    assemble m k (diagonal k (onto m c) x) = H m k c (assemble m k x) := by
  ext i
  obtain ⟨s,rfl⟩ := (point m).surjective i
  change _ = assemble m k x (gal m c⁻¹ (point m s))
  rw [point_action,map_inv,at_point,at_point,translation]

theorem decompose_action (c : Absolute) (f : Ω m → k) :
    decompose m k (H m k c f) = diagonal k (onto m c) (decompose m k f) := by
  apply (assemble m k).injective
  simp only [assemble_action,decompose,LinearEquiv.apply_symm_apply]

variable {k} {K : Type} [Field K] [CharZero K]

def extendBlock (ι : k →+* K) (x : Blocks k) : Blocks K :=
  ((ι x.1.1,ι x.1.2),(ι ∘ x.2.1,ι ∘ x.2.2))

omit [CharZero k] [CharZero K] in
theorem st_natural (ι : k →+* K) (s : S) (v : Plane k) :
    ι ∘ st k s v = st K s (ι ∘ v) := by
  change ι ∘ ((std s).map (Int.castRingHom k)).mulVec v =
    ((std s).map (Int.castRingHom K)).mulVec (ι ∘ v)
  ext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct]

theorem assemble_natural (ι : k →+* K) (x : Blocks k) :
    ι ∘ assemble m k x = assemble m K (extendBlock ι x) := by
  ext i
  obtain ⟨s,rfl⟩ := (point m).surjective i
  rw [Function.comp_apply,at_point,at_point]
  simp [synthesis,extendBlock,sg,← st_natural]

theorem decompose_natural (ι : k →+* K) (f : Ω m → k) :
    decompose m K (ι ∘ f) = extendBlock ι (decompose m k f) := by
  apply (assemble m K).injective
  rw [← assemble_natural]
  simp [decompose]

end
end Level23.Artin.CubicFamily.Split
