module

public import Level23.Monomial
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# An infinite family of dihedral representations

For the dihedral group of order 2n we use the character taking a generator
of the rotation subgroup to exp(2πi/n). Its induced representation acts by a
pair of inverse eigencharacters and by exchanging the two eigenlines.
The finite-group statements are unconditional for n ≥ 3. Inflation statements
require a supplied quotient and make no existence assertion about number fields.
-/

@[expose] public section

namespace Level23.DihedralFamily
noncomputable section

open DihedralGroup Representation

variable (n : ℕ) [NeZero n]

/-- The fundamental additive character of the cyclic rotation group. -/
def phase : AddChar (ZMod n) ℂ :=
  AddChar.zmodChar n (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one

theorem phase_formula (i : ZMod n) :
    phase n i = Complex.exp (2 * Real.pi * Complex.I / n) ^ i.val := rfl

theorem phase_injective : Function.Injective (phase n) := by
  intro i j h
  exact ZMod.val_injective n <| (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_inj
    (ZMod.val_lt i) (ZMod.val_lt j) h

theorem phase_distinct (hn : 3 ≤ n) : phase n 1 ≠ phase n (-1) := by
  intro he
  have hh := phase_injective n he
  have h2 : (↑(2 : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_ofNat, one_add_one_eq_two.symm, ← eq_neg_iff_add_eq_zero]
    exact hh
  exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp h2))

def matrices : DihedralGroup n → Matrix (Fin 2) (Fin 2) ℂ
  | r i => !![phase n i, 0; 0, phase n (-i)]
  | sr i => !![0, phase n (-i); phase n i, 0]

theorem matrices_mul (g h : DihedralGroup n) :
    matrices n (g * h) = matrices n g * matrices n h := by
  cases g <;> cases h <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [matrices, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, AddChar.map_add_eq_mul,
      mul_comm]

def rho : Representation ℂ (DihedralGroup n) (Fin 2 → ℂ) where
  toFun g := Matrix.toLinAlgEquiv' (matrices n g)
  map_one' := by
    rw [show matrices n 1 = 1 by
      change matrices n (r 0) = 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matrices, -r_zero], map_one]
  map_mul' g h := by rw [matrices_mul, map_mul]

theorem rotation_apply (i : ZMod n) (v : Fin 2 → ℂ) :
    rho n (r i) v = ![phase n i * v 0, phase n (-i) * v 1] := by
  change (matrices n _).mulVec v = _
  ext j
  fin_cases j <;> simp [matrices, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem reflection_apply (i : ZMod n) (v : Fin 2 → ℂ) :
    rho n (sr i) v = ![phase n (-i) * v 1, phase n i * v 0] := by
  change (matrices n _).mulVec v = _
  ext j
  fin_cases j <;> simp [matrices, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem faithful : Function.Injective (rho n) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g h
  have hh := congrFun (LinearMap.congr_fun h ![1, 0]) 0
  cases g with
  | r i =>
    have he : phase n i = phase n 0 := by simpa [rotation_apply] using hh
    rw [phase_injective n he, r_zero]
  | sr i => simp [reflection_apply] at hh

theorem rotation_det (i : ZMod n) : LinearMap.det (rho n (r i)) = 1 := by
  change LinearMap.det (Matrix.toLin' (matrices n (r i))) = _
  rw [LinearMap.det_toLin']
  simp [matrices, Matrix.det_fin_two, ← AddChar.map_add_eq_mul]

theorem reflection_det (i : ZMod n) : LinearMap.det (rho n (sr i)) = -1 := by
  change LinearMap.det (Matrix.toLin' (matrices n (sr i))) = _
  rw [LinearMap.det_toLin']
  simp [matrices, Matrix.det_fin_two, ← AddChar.map_add_eq_mul]

theorem rotation_trace (i : ZMod n) :
    LinearMap.trace ℂ _ (rho n (r i)) = phase n i + phase n (-i) := by
  change LinearMap.trace ℂ _ (Matrix.toLin' (matrices n (r i))) = _
  rw [Matrix.trace_toLin'_eq]
  simp [matrices, Matrix.trace, Fin.sum_univ_two]

theorem reflection_trace (i : ZMod n) :
    LinearMap.trace ℂ _ (rho n (sr i)) = 0 := by
  change LinearMap.trace ℂ _ (Matrix.toLin' (matrices n (sr i))) = _
  rw [Matrix.trace_toLin'_eq]
  simp [matrices, Matrix.trace, Fin.sum_univ_two]

/-- Rotation subgroup. -/
def rotations : Subgroup (DihedralGroup n) where
  carrier := Set.range r
  one_mem' := ⟨0,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨i+j,rfl⟩
  inv_mem' := by
    rintro _ ⟨i,rfl⟩
    exact ⟨-i,rfl⟩

def rotation (i : ZMod n) : rotations n := ⟨r i, i, rfl⟩

theorem rotations_index : (rotations n).index = 2 := by
  have hb : Function.Bijective (rotation n) := by
    constructor
    · intro i j h
      exact DihedralGroup.r.inj (congrArg Subtype.val h)
    · rintro ⟨_,⟨i,rfl⟩⟩
      exact ⟨i,rfl⟩
  have hc : Nat.card (rotations n) = n := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_eq_fintype_card, ZMod.card]
  have hi := (rotations n).index_mul_card
  rw [hc, DihedralGroup.nat_card] at hi
  exact Nat.eq_of_mul_eq_mul_right (NeZero.pos n) hi

/-- The eigencharacter of the first coordinate on the rotation subgroup. -/
def chi : rotations n →* ℂ where
  toFun g := matrices n g.val 0 0
  map_one' := (phase n).map_zero_eq_one
  map_mul' := by
    rintro ⟨_,⟨i,rfl⟩⟩ ⟨_,⟨j,rfl⟩⟩
    exact (phase n).map_add_eq_mul i j

theorem chi_rotation (i : ZMod n) : chi n (rotation n i) = phase n i := rfl

theorem chi_injective : Function.Injective (chi n) := by
  rintro ⟨_,⟨i,rfl⟩⟩ ⟨_,⟨j,rfl⟩⟩ h
  have hij := phase_injective n (show phase n i = phase n j from h)
  subst j
  rfl

theorem eigenvector (h : rotations n) :
    rho n h ![1, 0] = chi n h • ![1, 0] := by
  obtain ⟨_,⟨i,rfl⟩⟩ := h
  change rho n (r i) _ = phase n i • ![1, 0]
  ext j
  fin_cases j <;> simp [rotation_apply]

def representatives : Fin 2 → DihedralGroup n := ![1, sr 0]

omit [NeZero n] in
theorem cosets (g : DihedralGroup n) :
    ∃ i, ∃ h : rotations n, g = representatives n i * h := by
  cases g with
  | r i => exact ⟨0, rotation n i, (one_mul _).symm⟩
  | sr i =>
    refine ⟨1, rotation n i, ?_⟩
    change sr i = sr 0 * r i
    rw [sr_mul_r, zero_add]

theorem orbit_basis (i : Fin 2) :
    Pi.basisFun ℂ (Fin 2) i = rho n (representatives n i) ![1, 0] := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [Pi.basisFun_apply, representatives, reflection_apply]

/-- An explicit equivalence from Mathlib's induced module to the two-dimensional model. -/
def induction : (ind (rotations n).subtype (Monomial.line (chi n))).Equiv (rho n) :=
  Monomial.orbitEquiv (chi n) (rho n) ![1,0] (eigenvector n) (representatives n)
    (cosets n) (Pi.basisFun ℂ (Fin 2)) (orbit_basis n)

/-- A nonzero stable subspace contains both eigenlines. -/
private theorem stable_top (hn : 3 ≤ n) (W : Submodule ℂ (Fin 2 → ℂ)) (hW : W ≠ ⊥)
    (stable : ∀ (g : DihedralGroup n) (v : Fin 2 → ℂ), v ∈ W → rho n g v ∈ W) :
    W = ⊤ := by
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hex : ∃ w ∈ W, w 0 ≠ 0 := by
    by_cases h : v 0 = 0
    · refine ⟨_, stable (sr 0) v hv, ?_⟩
      have hh : v 1 ≠ 0 := by
        intro hz
        apply hv0
        ext i
        fin_cases i <;> assumption
      simpa [reflection_apply] using hh
    · exact ⟨v,hv,h⟩
  obtain ⟨w,hw,hw0⟩ := hex
  have he : (![1, 0] : Fin 2 → ℂ) ∈ W := by
    let a := (phase n 1 - phase n (-1)) * w 0
    have ha : a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (phase_distinct n hn)) hw0
    have hv' := W.sub_mem (stable (r 1) w hw) (W.smul_mem (phase n (-1)) hw)
    have h : rho n (r 1) w - phase n (-1) • w = a • ![1, 0] := by
      ext i
      fin_cases i <;> simp [rotation_apply, a, sub_mul]
    rw [h] at hv'
    simpa [smul_smul, ha] using W.smul_mem a⁻¹ hv'
  have hf : (![0, 1] : Fin 2 → ℂ) ∈ W := by
    simpa [reflection_apply] using stable (sr 0) _ he
  apply top_unique
  intro u _
  have hu : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [hu]
  exact W.add_mem (W.smul_mem _ he) (W.smul_mem _ hf)

variable {G : Type*} [Group G] (q : G →* DihedralGroup n)

theorem pullback_irreducible (hn : 3 ≤ n) (hq : Function.Surjective q) :
    Representation.IsIrreducible ((rho n).comp q) := by
  have : Nontrivial (Subrepresentation ((rho n).comp q)) := by
    refine ⟨⊥, ⊤, fun h ↦ ?_⟩
    exact (bot_ne_top : (⊥ : Submodule ℂ (Fin 2 → ℂ)) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  apply Subrepresentation.toSubmodule_injective
  apply stable_top n hn _ (fun h ↦ hW (Subrepresentation.toSubmodule_injective h))
  intro g v hv
  obtain ⟨u,rfl⟩ := hq g
  exact W.apply_mem_toSubmodule u hv

theorem irreducible (hn : 3 ≤ n) : (rho n).IsIrreducible :=
  pullback_irreducible n (MonoidHom.id _) hn Function.surjective_id

theorem pullback_induced (hq : Function.Surjective q) :
    Nonempty ((ind ((rotations n).comap q).subtype
      (Monomial.line ((chi n).comp (q.subgroupComap (rotations n))))).Equiv ((rho n).comp q)) :=
  Monomial.pullback (chi n) (rho n) q hq ![1, 0] (eigenvector n) (representatives n)
    (cosets n) (Pi.basisFun ℂ (Fin 2)) (orbit_basis n)

theorem pullback_finite : (Set.range ((rho n).comp q)).Finite := by
  apply (Set.finite_range (rho n)).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨q g,rfl⟩

theorem pullback_odd (c : G) (hc : ∃ i, q c = sr i) :
    LinearMap.det (((rho n).comp q) c) = -1 := by
  obtain ⟨i,hi⟩ := hc
  rw [MonoidHom.comp_apply, hi, reflection_det]

theorem pullback_continuous [TopologicalSpace G] [TopologicalSpace (DihedralGroup n)]
    [DiscreteTopology (DihedralGroup n)] [TopologicalSpace (Module.End ℂ (Fin 2 → ℂ))]
    (hq : Continuous q) : Continuous ((rho n).comp q) :=
  (continuous_of_discreteTopology : Continuous (rho n)).comp hq

theorem pullback_index (hq : Function.Surjective q) :
    ((rotations n).comap q).index = 2 := by
  rw [Subgroup.index_comap_of_surjective _ hq, rotations_index]

theorem pullback_kernel : ((rho n).comp q).ker = q.ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply]
  exact map_eq_one_iff _ (faithful n)

theorem pullback_card (hq : Function.Surjective q) :
    Nat.card (Set.range ((rho n).comp q)) = 2 * n := by
  have he : Set.range ((rho n).comp q) = Set.range (rho n) := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨q g,rfl⟩
    · rintro ⟨g,rfl⟩
      obtain ⟨u,rfl⟩ := hq g
      exact ⟨u,rfl⟩
  rw [he, Nat.card_range_of_injective (faithful n), DihedralGroup.nat_card]

/-- Oddness at a distinguished element is exactly the reflection condition. -/
theorem pullback_odd_iff (c : G) :
    LinearMap.det (((rho n).comp q) c) = -1 ↔ ∃ i, q c = sr i := by
  refine ⟨fun h ↦ ?_, pullback_odd n q c⟩
  rw [MonoidHom.comp_apply] at h
  cases hq : q c with
  | sr i => exact ⟨i,rfl⟩
  | r i =>
    rw [hq, rotation_det] at h
    norm_num at h

private theorem factor (g : DihedralGroup n) (z : ℂ) :
    LinearMap.det (1 - z • rho n g) = Matrix.det (1 - z • matrices n g) := by
  have he : 1 - z • rho n g = Matrix.toLinAlgEquiv' (1 - z • matrices n g) := by
    rw [map_sub, map_one, map_smul]
    rfl
  rw [he]
  exact LinearMap.det_toLin' _

/-- Full-space local denominator for a rotation. -/
theorem rotation_factor (i : ZMod n) (z : ℂ) :
    LinearMap.det (1 - z • rho n (r i)) = (1 - z * phase n i) * (1 - z * phase n (-i)) := by
  rw [factor]
  simp [matrices, Matrix.det_fin_two]

/-- Full-space local denominator for a reflection. -/
theorem reflection_factor (i : ZMod n) (z : ℂ) :
    LinearMap.det (1 - z • rho n (sr i)) = 1 - z ^ 2 := by
  rw [factor]
  simp [matrices, Matrix.det_fin_two]
  rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one,
    mul_one, pow_two]

end
end Level23.DihedralFamily
