module
public import Level23.GeoBridgeRegular
public import Mathlib.FieldTheory.Galois.Infinite

/-! Every irreducible Artin representation of the absolute Galois group
of ℚ is realized on the geometric points of the fixed field of its kernel.
The field of coefficients and the finite Galois field play different roles. -/
@[expose] public section
open Level23.Artin Level23.ArtinMotive Level23.ArtinMotive.Geometry
open scoped Classical
namespace Level23.LineB.Corner
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (ρ : Representation K Absolute V)

theorem open_kernel [TopologicalSpace (Module.End K V)] [T1Space (Module.End K V)]
    (hc : Continuous ρ) (hf : (Set.range ρ).Finite) :
    IsOpen (ρ.toHomUnits.ker : Set Absolute) := by
  have he : (ρ.toHomUnits.ker : Set Absolute) = ρ ⁻¹' (Set.range ρ \ {1})ᶜ := by
    ext g
    simp only [SetLike.mem_coe,MonoidHom.mem_ker,Set.mem_preimage,Set.mem_compl_iff,
      Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_range_self,true_and,not_not]
    exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩
  rw [he]
  exact (hf.sdiff (t := {1})).isClosed.isOpen_compl.preimage hc

theorem fixed_number_field (ho : IsOpen (ρ.toHomUnits.ker : Set Absolute)) :
    ∃ (F : IntermediateField ℚ Qbar) (_ : NumberField F),
      IsGalois ℚ F ∧ F.fixingSubgroup = ρ.toHomUnits.ker := by
  let H : ClosedSubgroup Absolute := ⟨ρ.toHomUnits.ker,Subgroup.isClosed_of_isOpen _ ho⟩
  let F := IntermediateField.fixedField H.toSubgroup
  have he : F.fixingSubgroup = ρ.toHomUnits.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have hf : FiniteDimensional ℚ F := by
    apply (InfiniteGalois.isOpen_iff_finite F).mp
    rw [he]
    exact ho
  have hn : IsGalois ℚ F := by
    rw [← InfiniteGalois.normal_iff_isGalois,he]
    exact MonoidHom.normal_ker _
  exact ⟨F,{ to_finiteDimensional := hf },hn,he⟩

section
variable (F : IntermediateField ℚ Qbar) [NumberField F]
    (he : F.fixingSubgroup = ρ.toHomUnits.ker)

def pointLift (x : Points F) : Absolute :=
  AlgEquiv.ofBijective (x.liftNormal Qbar) (AlgHom.normal_bijective ℚ Qbar Qbar _)

theorem pointLift_apply (x : Points F) (z : F) : pointLift F x z.val = x z :=
  x.liftNormal_commutes Qbar z

omit [NumberField F] in
theorem agrees (g h : Absolute) (hgh : ∀ z : F, g z.val = h z.val)
    (he : F.fixingSubgroup = ρ.toHomUnits.ker) :
    ρ.toHomUnits g = ρ.toHomUnits h := by
  rw [← inv_mul_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,← he,
    IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  change g.symm (h z) = z
  exact (congrArg g.symm (hgh ⟨z,hz⟩).symm).trans (g.symm_apply_apply _)

include he

theorem pointLift_equivariant (g : Absolute) (x : Points F) :
    ρ.toHomUnits (pointLift F (pointsAction F g x)) =
      ρ.toHomUnits g * ρ.toHomUnits (pointLift F x) := by
  rw [← map_mul]
  apply agrees ρ F _ _ _ he
  intro z
  rw [pointLift_apply]
  change g (x z) = g (pointLift F x z.val)
  rw [pointLift_apply]

theorem pointLift_one : ρ.toHomUnits (pointLift F F.val) = 1 := by
  rw [← map_one ρ.toHomUnits]
  exact agrees ρ F _ _ (pointLift_apply F F.val) he

def geometric_coefficient (hF : F.fixingSubgroup = ρ.toHomUnits.ker) (l : Module.Dual K V) :
    Representation.IntertwiningMap ρ (hZero K (geometricAction F)) where
  toLinearMap :=
    { toFun := fun v x => l (ρ (pointLift F ((pointsEquiv F).symm x))⁻¹ v)
      map_add' := by intro x y; funext h; simp
      map_smul' := by intro c x; funext h; simp }
  isIntertwining' g := by
    ext x y
    obtain ⟨y,rfl⟩ := (pointsEquiv F).surjective y
    change l (ρ (pointLift F ((pointsEquiv F).symm (pointsEquiv F y)))⁻¹ (ρ g x)) =
      l (ρ (pointLift F ((pointsEquiv F).symm
        (geometricAction F g⁻¹ (pointsEquiv F y))))⁻¹ x)
    rw [pointsEquiv_action,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    have h : ρ.toHomUnits (pointLift F (pointsAction F g⁻¹ y))⁻¹ =
        ρ.toHomUnits (pointLift F y)⁻¹ * ρ.toHomUnits g := by
      rw [map_inv,pointLift_equivariant ρ F hF,map_inv,map_inv,mul_inv_rev,inv_inv]
    exact congrArg (fun u : (Module.End K V)ˣ => l (u.val x)) h.symm

theorem geometric_embedding [ρ.IsIrreducible] [Nontrivial V] :
    ∃ U : Subrepresentation (hZero K (geometricAction F)),
      Nonempty (ρ.Equiv U.toRepresentation) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero K hv
  let T := geometric_coefficient ρ F he l
  have hn : T ≠ 0 := by
    intro h
    have h' : T v (pointsEquiv F F.val) = 0 := by rw [h]; rfl
    change l (ρ (pointLift F ((pointsEquiv F).symm (pointsEquiv F F.val)))⁻¹ v) = 0 at h'
    rw [Equiv.symm_apply_apply] at h'
    have h1 : ρ (pointLift F F.val)⁻¹ = 1 := by
      have hh : ρ.toHomUnits (pointLift F F.val)⁻¹ = 1 := by
        rw [map_inv,pointLift_one ρ F he,inv_one]
      exact congrArg Units.val hh
    rw [h1] at h'
    exact hl h'
  have ht := (Representation.IsIrreducible.injective_or_eq_zero T).resolve_right hn
  let e : V ≃ₗ[K] T.range.toSubmodule := LinearEquiv.ofInjective T.toLinearMap ht
  exact ⟨T.range,⟨.mk e (fun g => LinearMap.ext (fun x =>
    Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ T g x)))⟩⟩
end

/-- The arithmetic field F is determined by the kernel. A single number
field E of coefficients and a single cycle work for all realizations. -/
def HasGeometricModel : Prop :=
  ∃ (F : IntermediateField ℚ Qbar) (_ : NumberField F),
    IsGalois ℚ F ∧ F.fixingSubgroup = ρ.toHomUnits.ker ∧
    ∃ (E : IntermediateField ℚ Qbar) (_ : NumberField E)
      (P : Piece (geometricAction F) E) (i : E →+* K),
      Nonempty (ρ.Equiv (P.extend i).rep) ∧ (P.extend (algebraMap E Qbar)).Simple ∧
      (∃! c : Orbit (geometricAction F) → E, realize (geometricAction F) c = P.p) ∧
      Module.finrank K V = P.degree ∧
      (∀ j : E →+* ℂ, Realization F (P.extend j) P.degree) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (E →+* AlgebraicClosure ℚ_[ℓ]) ∧
        ∀ j : E →+* AlgebraicClosure ℚ_[ℓ], Realization F (P.extend j) P.degree

theorem galois_descent [CharZero K] [IsAlgClosed K] [ρ.IsIrreducible] [Nontrivial V]
    (ho : IsOpen (ρ.toHomUnits.ker : Set Absolute)) : HasGeometricModel ρ := by
  obtain ⟨F,hF,hg,hk⟩ := fixed_number_field ρ ho
  obtain ⟨U,⟨e⟩⟩ := geometric_embedding ρ F hk
  let j := (IsAlgClosed.lift : Qbar →ₐ[ℚ] K).toRingHom
  obtain ⟨Q,⟨d⟩,hd,_,hr⟩ := realization j U
  have hq := hd.mp ((equiv_iff e).mp inferInstance)
  obtain ⟨E,hE,P,rfl⟩ := Q.over_number_field
  rw [P.tower] at d
  refine ⟨F,hF,hg,hk,E,hE,P,j.comp (algebraMap E Qbar),⟨e.trans d⟩,hq,full _ P.p P.equivariant,
    e.toLinearEquiv.finrank_eq.trans (hr.trans (P.rank_extend _)),realization_all _ E P hq,?_⟩
  intro ℓ _
  exact ⟨⟨(IsAlgClosed.lift : E →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ]).toRingHom⟩,
    realization_all _ E P hq⟩

theorem artin_descent [CharZero K] [IsAlgClosed K] [ρ.IsIrreducible] [Nontrivial V]
    [TopologicalSpace (Module.End K V)] [T1Space (Module.End K V)]
    (hc : Continuous ρ) (hf : (Set.range ρ).Finite) : HasGeometricModel ρ :=
  galois_descent ρ (open_kernel ρ hc hf)

theorem artin_iff [CharZero K] [IsAlgClosed K] [Nontrivial V]
    [TopologicalSpace (Module.End K V)] [T1Space (Module.End K V)] :
    HasGeometricModel ρ ↔ ρ.IsIrreducible ∧ Continuous ρ ∧ (Set.range ρ).Finite := by
  constructor
  · rintro ⟨F,hF,_,_,E,_,P,i,⟨e⟩,hp,_⟩
    refine ⟨(equiv_iff e).mpr ((P.extend i).irreducible.mpr (P.absolute E hp i)),?_⟩
    let T := e.toLinearEquiv
    let φ : Module.End K (P.extend i).image → Module.End K V := fun t =>
      T.symm.toLinearMap.comp (t.comp T.toLinearMap)
    have h : (ρ : Absolute → Module.End K V) = φ ∘ (P.extend i).rep := by
      funext g
      apply LinearMap.ext
      intro v
      change ρ g v = T.symm ((P.extend i).rep g (T v))
      exact T.eq_symm_apply.mpr (LinearMap.congr_fun (e.isIntertwining' g) v)
    let _ : TopologicalSpace (Module.End K (P.extend i).image) := ⊥
    let _ : DiscreteTopology (Module.End K (P.extend i).image) := ⟨rfl⟩
    rw [h,Set.range_comp]
    exact ⟨(continuous_of_discreteTopology : Continuous φ).comp (continuous_realization F _),
      (P.extend i).finite.image φ⟩
  rintro ⟨hi,hc,hf⟩
  exact artin_descent ρ hc hf

end
end Level23.LineB.Corner
