module
public import Level23.SplBridgeDensity

/-! The subspace spanned by the translates of an irreducible character
has dimension exactly the square of the degree. -/
@[expose] public section
open Module Representation
open scoped MonoidAlgebra
namespace Level23.LineB.Character
noncomputable section

variable {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V)

def translates (χ : G → k) : Submodule k (G → k) :=
  Submodule.span k (Set.range fun g => fun h => χ (g*h))

def coefficients : End k V →ₗ[k] (G → k) where
  toFun T g := LinearMap.trace k V (T * ρ g)
  map_add' T U := by ext g; simp only [add_mul,map_add,Pi.add_apply]
  map_smul' c T := by ext g; simp only [smul_mul_assoc,map_smul,Pi.smul_apply,RingHom.id_apply]

theorem coefficients_apply (g : G) : coefficients ρ (ρ g) = fun h => ρ.character (g*h) :=
  funext fun _ => by rw [character,map_mul]; rfl

theorem translates_le : translates ρ.character ≤ LinearMap.range (coefficients ρ) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact ⟨ρ g,coefficients_apply ρ g⟩

theorem combination (x : k[G]) :
    coefficients ρ (ρ.asAlgebraHom x) ∈ translates ρ.character := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
  | single g a =>
    rw [asAlgebraHom_single,map_smul,coefficients_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self g))

variable [FiniteDimensional k V]

theorem finite : FiniteDimensional k (translates ρ.character) :=
  Submodule.finiteDimensional_of_le (translates_le ρ)

theorem bound : finrank k (translates ρ.character) ≤ (finrank k V)^2 := by
  apply (Submodule.finrank_mono (translates_le ρ)).trans
  apply (LinearMap.finrank_range_le _).trans
  rw [pow_two]
  exact (Module.finrank_linearMap k k V V).le

variable [IsAlgClosed k] [ρ.IsIrreducible]

theorem full : translates ρ.character = LinearMap.range (coefficients ρ) := by
  refine le_antisymm (translates_le ρ) ?_
  rintro _ ⟨T,rfl⟩
  obtain ⟨x,rfl⟩ := density ρ T
  exact combination ρ x

theorem faithful : Function.Injective (coefficients ρ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro T ht
  apply trace_nondegenerate
  intro S
  obtain ⟨x,rfl⟩ := density ρ S
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero,mul_zero,map_zero]
  | add x y hx hy => rw [map_add,mul_add,map_add,hx,hy,zero_add]
  | single g a =>
    rw [asAlgebraHom_single,mul_smul_comm,map_smul]
    exact (congrArg (a • ·) (congrFun ht g)).trans (smul_zero a)

theorem square_rank : finrank k (translates ρ.character) = (finrank k V)^2 := by
  rw [full,LinearMap.finrank_range_of_inj (faithful ρ),pow_two]
  exact Module.finrank_linearMap k k V V

end
end Level23.LineB.Character
