module

public import Level23.Rec130Burnside

/-! Character rigidity with just one irreducible input. No semisimplicity is
required on the other side. Equality at the identity gives equality of dimensions
in characteristic zero. All further arguments use the trace pairing, a linear
section of the group algebra action and rank-one operators. -/
@[expose] public section
open scoped MonoidAlgebra
namespace Level23.LineB.Baez
noncomputable section

variable {k G V W : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) [ρ.IsIrreducible]
    (h : ∀ g : G, LinearMap.trace k V (ρ g) = LinearMap.trace k W (σ g))

include h

omit [IsAlgClosed k] [ρ.IsIrreducible] in
theorem trace_rank : Module.finrank k V = Module.finrank k W := by
  have he := h 1
  rw [map_one ρ,map_one σ,LinearMap.trace_one,LinearMap.trace_one] at he
  exact Nat.cast_injective (R := k) he

omit [IsAlgClosed k] [CharZero k] [ρ.IsIrreducible] [FiniteDimensional k V] [FiniteDimensional k W] in
theorem trace_linear (x : k[G]) :
    LinearMap.trace k V (ρ.asAlgebraHom x) = LinearMap.trace k W (σ.asAlgebraHom x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single g a => rw [Representation.asAlgebraHom_single,Representation.asAlgebraHom_single,
      map_smul,map_smul,h g]

omit [CharZero k] [FiniteDimensional k W] in
theorem trace_kernel (x : k[G]) (hx : σ.asAlgebraHom x = 0) : ρ.asAlgebraHom x = 0 := by
  apply trace_test ρ x
  intro g
  rw [← ρ.asAlgebraHom_of,← map_mul,trace_linear ρ σ h,map_mul,hx,zero_mul,map_zero]

omit [CharZero k] [FiniteDimensional k W] in
theorem trace_relation {x y : k[G]} (hxy : σ.asAlgebraHom x = σ.asAlgebraHom y) :
    ρ.asAlgebraHom x = ρ.asAlgebraHom y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply trace_kernel ρ σ h
  rw [map_sub,hxy,sub_self]

/-- Equality of the traces forces the two images of the group algebra to be
the full endomorphism algebras with the same linear relations. -/
theorem trace_transport :
    ∃ T : Module.End k V ≃ₗ[k] Module.End k W, ∀ x : k[G], T (ρ.asAlgebraHom x) =
      σ.asAlgebraHom x := by
  obtain ⟨J,hJ⟩ := LinearMap.exists_rightInverse_of_surjective ρ.asAlgebraHom.toLinearMap
    (LinearMap.range_eq_top.mpr (burnside ρ))
  have hj (A : Module.End k V) : ρ.asAlgebraHom (J A) = A := LinearMap.congr_fun hJ A
  let T : Module.End k V →ₗ[k] Module.End k W := σ.asAlgebraHom.toLinearMap.comp J
  have hi : Function.Injective T := by
    intro A B he
    exact (hj A).symm.trans ((trace_relation ρ σ h (x := J A) (y := J B) he).trans (hj B))
  have hd : Module.finrank k (Module.End k V) = Module.finrank k (Module.End k W) := by
    rw [Module.finrank_linearMap k k V V,Module.finrank_linearMap k k W W,trace_rank ρ σ h]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  refine ⟨LinearEquiv.ofBijective T ⟨hi,hs⟩,fun x => ?_⟩
  obtain ⟨A,hA⟩ := hs (σ.asAlgebraHom x)
  have he := trace_relation ρ σ h (x := J A) (y := x) hA
  rw [hj] at he
  rw [← he]
  exact hA

/-- An irreducible representation is determined among *all* finite-dimensional
representations by its character, also for infinite groups. -/
theorem rigidity : Nonempty (ρ.Equiv σ) := by
  obtain ⟨T,ht⟩ := trace_transport ρ σ h
  have hm (g : G) (A : Module.End k V) : T (ρ g * A) = σ g * T A := by
    obtain ⟨x,rfl⟩ := burnside ρ A
    rw [← ρ.asAlgebraHom_of,← map_mul,ht,map_mul,σ.asAlgebraHom_of,ht]
  have hn : Nontrivial ρ.asModule := IsSimpleModule.nontrivial k[G] _
  have hv : Nontrivial V := ρ.asModuleEquiv.injective.nontrivial
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero k hv
  have he : T (φ.smulRight v) ≠ 0 := by
    rw [ne_eq,T.map_eq_zero_iff]
    intro he
    exact smul_ne_zero hφ hv (LinearMap.congr_fun he v)
  obtain ⟨w, hw⟩ : ∃ w, T (φ.smulRight v) w ≠ 0 := by
    by_contra! h0
    exact he (LinearMap.ext h0)
  let f : V →ₗ[k] W := (LinearMap.applyₗ w).comp
    (T.toLinearMap.comp (LinearMap.smulRightₗ φ))
  have hf (g : G) : f.comp (ρ g) = (σ g).comp f := by
    apply LinearMap.ext
    intro a
    change T (φ.smulRight (ρ g a)) w = σ g (T (φ.smulRight a) w)
    have er : φ.smulRight (ρ g a) = ρ g * φ.smulRight a := by
      apply LinearMap.ext
      intro b
      rw [Module.End.mul_apply,LinearMap.smulRight_apply,LinearMap.smulRight_apply,map_smul]
    rw [er,hm]
    rfl
  let L : Representation.IntertwiningMap ρ σ := ⟨f,hf⟩
  have hi : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero L).resolve_right (fun hz =>
      hw (congrArg (fun l : Representation.IntertwiningMap ρ σ => l v) hz))
  exact ⟨L.ofBijective ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (trace_rank ρ σ h)).mp hi⟩⟩

end
end Level23.LineB.Baez
