module
public import Level23.UnitarySlot

/-! Isometries induced by symmetries of a Gram kernel. -/
@[expose] public section
namespace Level23.Gram.Kernel
noncomputable section

variable {ι : Type} (P : Kernel ι)

def lift (f : ι → ι) (h : ∀ i j, P.K (f i) (f j) = P.K i j) :
    P.Space →ₗᵢ[ℂ] P.Space :=
  (P.synth (fun i => P.generator (f i)) fun i j =>
    (P.inner_generator (f i) (f j)).trans (h i j)).fromCompletion

theorem lift_apply (f : ι → ι) (h : ∀ i j, P.K (f i) (f j) = P.K i j) (i : ι) :
    P.lift f h (P.generator i) = P.generator (f i) :=
  P.synth_generator (fun i => P.generator (f i)) (fun a b =>
    (P.inner_generator (f a) (f b)).trans (h a b)) i

theorem lift_unique {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T S : P.Space →ₗᵢ[ℂ] H) (h : ∀ i, T (P.generator i) = S (P.generator i)) : T = S := by
  have he := P.unique T.toContinuousLinearMap S.toContinuousLinearMap h
  exact LinearIsometry.ext fun x => DFunLike.congr_fun he x

end
end Level23.Gram.Kernel
