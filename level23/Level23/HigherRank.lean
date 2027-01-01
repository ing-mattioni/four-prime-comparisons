module

public import Level23.MonomialSimple
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.NormNum

/-!
# Faithful irreducible induced representations in every positive rank

Use the group of all signed permutations of a finite coordinate set. Its
stabilizer of one coordinate carries the corresponding sign character.
Induction produces the signed permutation matrices, irreducibly over every
field of characteristic zero. All groups, characters and coset representatives
are explicit. No claim is made about realizing these groups over ℚ.
-/

@[expose] public section

namespace Level23.HigherRank
noncomputable section

open Representation

/-- A signed permutation remembers the sign on each source coordinate. -/
@[ext] structure Signed (ι : Type*) where
  perm : Equiv.Perm ι
  weight : ι → ℤˣ

namespace Signed

variable {ι : Type*}

instance : One (Signed ι) := ⟨⟨1, fun _ ↦ 1⟩⟩
instance : Mul (Signed ι) := ⟨fun g h ↦
  ⟨g.perm * h.perm, fun i ↦ g.weight (h.perm i) * h.weight i⟩⟩
instance : Inv (Signed ι) := ⟨fun g ↦ ⟨g.perm⁻¹, fun i ↦ (g.weight (g.perm.symm i))⁻¹⟩⟩

@[simp] theorem perm_one : (1 : Signed ι).perm = 1 := rfl
@[simp] theorem weight_one (i : ι) : (1 : Signed ι).weight i = 1 := rfl
@[simp] theorem perm_mul (g h : Signed ι) : (g*h).perm = g.perm*h.perm := rfl
@[simp] theorem weight_mul (g h : Signed ι) (i : ι) :
    (g*h).weight i = g.weight (h.perm i) * h.weight i := rfl
@[simp] theorem perm_inv (g : Signed ι) : g⁻¹.perm = g.perm⁻¹ := rfl
@[simp] theorem weight_inv (g : Signed ι) (i : ι) :
    g⁻¹.weight i = (g.weight (g.perm.symm i))⁻¹ := rfl

instance : Group (Signed ι) where
  mul_assoc g h k := by ext <;> simp [mul_assoc]
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> simp

/-- Underlying pair of a permutation and a sign assignment. -/
def asPair (ι : Type*) : Signed ι ≃ Equiv.Perm ι × (ι → ℤˣ) where
  toFun g := (g.perm, g.weight)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite ι] : Finite (Signed ι) := Finite.of_equiv _ (asPair ι).symm

theorem order (ι : Type*) [Fintype ι] :
    Nat.card (Signed ι) = Nat.factorial (Fintype.card ι) * 2 ^ Fintype.card ι := by
  classical
  rw [Nat.card_congr (asPair ι), Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fun, Fintype.card_units_int]

end Signed

variable {ι : Type*} (o : ι)

/-- The subgroup fixing the distinguished axis as a line. -/
def stabilizer : Subgroup (Signed ι) where
  carrier := {g | g.perm o = o}
  one_mem' := rfl
  mul_mem' {g h} hg hh := by
    change g.perm (h.perm o) = o
    rw [show h.perm o = o from hh]
    exact hg
  inv_mem' {g} hg := by
    change g.perm.symm o = o
    exact g.perm.symm_apply_eq.mpr (Eq.symm hg)

variable (k : Type*) [Field k]

/-- Character of the stabilizer on the distinguished axis. -/
def chi : stabilizer o →* k where
  toFun h := (h.val.weight o : ℤ)
  map_one' := by change ((↑(1 : ℤˣ) : ℤ) : k) = 1; simp
  map_mul' g h := by
    change ((↑((g.val * h.val).weight o) : ℤ) : k) = _
    rw [Signed.weight_mul, show h.val.perm o = o from h.property, Units.val_mul, Int.cast_mul]

variable [DecidableEq ι]

def rep (i : ι) : Signed ι := ⟨Equiv.swap o i, fun _ ↦ 1⟩

def chart : Monomial.Chart (stabilizer o) ι where
  r := rep o
  cover g := by
    refine ⟨g.perm o, ?_, ?_⟩
    · refine ⟨⟨(rep o (g.perm o))⁻¹ * g, ?_⟩, (mul_inv_cancel_left _ _).symm⟩
      change ((rep o (g.perm o)).perm).symm (g.perm o) = o
      rw [Equiv.symm_apply_eq]
      simp [rep]
    · rintro j ⟨h,rfl⟩
      change j = (Equiv.swap o j) (h.val.perm o)
      rw [show h.val.perm o = o from h.property, Equiv.swap_apply_left]

/-- The stabilizer element left over when moving one representative. -/
def shift (g : Signed ι) (i : ι) : stabilizer o :=
  ⟨(rep o (g.perm i))⁻¹ * (g * rep o i), by
    change (Equiv.swap o (g.perm i)).symm (g.perm (Equiv.swap o i o)) = o
    rw [Equiv.symm_apply_eq, Equiv.swap_apply_left, Equiv.swap_apply_left]⟩

theorem move (g : Signed ι) (i : ι) :
    g * (chart o).r i = (chart o).r (g.perm i) * (shift o g i).val :=
  (mul_inv_cancel_left _ _).symm

theorem chi_shift (g : Signed ι) (i : ι) :
    chi o k (shift o g i) = (g.weight i : ℤ) := by
  simp [chi, shift, rep]

def flip (i : ι) : Signed ι := ⟨1, fun j ↦ if j = i then -1 else 1⟩

variable [CharZero k]

theorem separates : (chart o).Separates (chi o k) := by
  intro i j h
  refine ⟨flip i, shift o (flip i), move o (flip i), ?_⟩
  rw [chi_shift, chi_shift]
  norm_num [flip, h.symm]

variable [Fintype ι]

/-- The signed coordinate representation. -/
def rho : Representation k (Signed ι) (ι → k) := (chart o).model (chi o k)

def induction : (ind (stabilizer o).subtype (Monomial.line (chi o k))).Equiv (rho o k) :=
  (chart o).toModel (chi o k)

theorem irreducible : (rho o k).IsIrreducible :=
  (chart o).irreducible (chi o k) (separates o k)

omit [CharZero k] in
theorem basis_action (g : Signed ι) (i : ι) :
    rho o k g (Pi.basisFun k ι i) = ((g.weight i : ℤ) : k) • Pi.basisFun k ι (g.perm i) := by
  change (chart o).action (chi o k) g _ = _
  rw [Monomial.Chart.action_basis, move, Monomial.Chart.col_mul, chi_shift]

theorem faithful : Function.Injective (rho o k) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g h
  have he (i : ι) : (((g.weight i : ℤ) : k) • Pi.basisFun k ι (g.perm i)) i = 1 := by
    rw [← basis_action o, h, Module.End.one_apply]
    simp
  have hp (i : ι) : g.perm i = i := by
    by_contra hn
    have hh := he i
    simp [Pi.basisFun_apply, Ne.symm hn] at hh
  refine Signed.ext (Equiv.ext hp) (funext fun i ↦ ?_)
  apply Units.ext
  have hw := he i
  rw [hp i] at hw
  change (g.weight i : ℤ) = 1
  apply Int.cast_injective (α := k)
  simpa using hw

omit [CharZero k] in
theorem finite_image : (Set.range (rho o k)).Finite := Set.finite_range _

theorem image_order :
    Nat.card (Set.range (rho o k)) = Nat.factorial (Fintype.card ι) * 2 ^ Fintype.card ι := by
  rw [Nat.card_range_of_injective (faithful o k), Signed.order]

omit [CharZero k] in
theorem induced_dimension :
    Module.finrank k (IndV (stabilizer o).subtype (Monomial.line (chi o k))) = Fintype.card ι :=
  (chart o).dimension (chi o k)

omit [CharZero k] in
theorem index : (stabilizer o).index = Fintype.card ι := by
  let f : ι → Signed ι ⧸ stabilizer o := fun i ↦ QuotientGroup.mk (rep o i)
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      have hh : (rep o i)⁻¹ * rep o j ∈ stabilizer o := QuotientGroup.eq.mp h
      change (Equiv.swap o i).symm (Equiv.swap o j o) = o at hh
      rw [Equiv.symm_apply_eq, Equiv.swap_apply_left, Equiv.swap_apply_left] at hh
      exact hh.symm
    · intro x
      obtain ⟨g,rfl⟩ := Quotient.exists_rep x
      obtain ⟨i,h,rfl⟩ := ((chart o).cover g).exists
      exact ⟨i,(QuotientGroup.mk_mul_of_mem _ h.property).symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf).symm).trans Nat.card_eq_fintype_card

/-- In every positive rank there is an explicit finite group with a faithful
irreducible representation induced from a one-dimensional character. -/
theorem every_rank (n : ℕ) (hn : 0 < n) :
    ∃ (H : Subgroup (Signed (Fin n))) (χ : H →* k)
      (π : Representation k (Signed (Fin n)) (Fin n → k)),
      H.index = n ∧ Module.finrank k (Fin n → k) = n ∧
      Nonempty ((ind H.subtype (Monomial.line χ)).Equiv π) ∧ π.IsIrreducible ∧
      Function.Injective π ∧ (Set.range π).Finite ∧
      Nat.card (Set.range π) = Nat.factorial n * 2 ^ n := by
  let i : Fin n := ⟨0,hn⟩
  refine ⟨stabilizer i, chi i k, rho i k, ?_, ?_, ⟨induction i k⟩,
    irreducible i k, faithful i k, finite_image i k, ?_⟩
  · rw [index, Fintype.card_fin]
  · rw [Module.finrank_pi, Fintype.card_fin]
  · rw [image_order, Fintype.card_fin]

omit [CharZero k] in
theorem matrix_entry (g : Signed ι) (i j : ι) :
    LinearMap.toMatrix (Pi.basisFun k ι) (Pi.basisFun k ι) (rho o k g) j i =
      if g.perm i = j then ((g.weight i : ℤ) : k) else 0 := by
  rw [LinearMap.toMatrix_apply, basis_action, map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_apply]

omit [CharZero k] in
/-- Each fixed coordinate contributes its sign to the character. -/
theorem character (g : Signed ι) :
    LinearMap.trace k _ (rho o k g) =
      ∑ i, if g.perm i = i then ((g.weight i : ℤ) : k) else 0 := by
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k ι)]
  simp only [Matrix.trace, Matrix.diag_apply, matrix_entry]

variable {G : Type*} [Group G] (q : G →* Signed ι)

omit [CharZero k] in
theorem pullback_induced (hq : Function.Surjective q) :
    Nonempty ((ind ((stabilizer o).comap q).subtype
      (Monomial.line ((chi o k).comp (q.subgroupComap (stabilizer o))))).Equiv ((rho o k).comp q)) := by
  let D := chart o
  let χ := chi o k
  exact Monomial.pullback χ (D.model χ) q hq (D.col χ 1)
    (fun h => by rw [D.model_col, mul_one]; simpa using D.col_right χ 1 h)
    D.r (fun g => (D.cover g).exists) (Pi.basisFun k ι)
    (fun i => by rw [D.model_col, mul_one, D.col_rep])

theorem pullback_irreducible (hq : Function.Surjective q) :
    Representation.IsIrreducible ((rho o k).comp q) := by
  have : Nonempty ι := ⟨o⟩
  have : Nontrivial (Subrepresentation ((rho o k).comp q)) := by
    refine ⟨⊥, ⊤, fun h ↦ ?_⟩
    exact (bot_ne_top : (⊥ : Submodule k (ι → k)) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  let U : Subrepresentation (rho o k) :=
    ⟨W.toSubmodule, fun g _ hv ↦ by
      obtain ⟨u,rfl⟩ := hq g
      exact W.apply_mem_toSubmodule u hv⟩
  have : IsSimpleOrder (Subrepresentation (rho o k)) := irreducible o k
  rcases eq_bot_or_eq_top U with hu|hu
  · have hh := congrArg Subrepresentation.toSubmodule hu
    exact (hW (Subrepresentation.toSubmodule_injective hh)).elim
  · have hh := congrArg Subrepresentation.toSubmodule hu
    exact Subrepresentation.toSubmodule_injective hh

end
end Level23.HigherRank
