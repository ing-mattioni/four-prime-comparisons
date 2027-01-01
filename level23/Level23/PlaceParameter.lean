module
public import Level23.ArtinConductor

/-!
The ramified decomposition group and its two characters.  Inertia at 23
has two elements.  Every decomposition element centralizes its unique
nontrivial element, hence belongs to inertia.  The columns below are
integral eigenvectors in the augmentation coordinates of the cubic.
-/
@[expose] public section
open NumberField
open scoped Pointwise
namespace Level23.Artin
noncomputable section

def reflectionBasis (s : S) : Matrix (Fin 2) (Fin 2) ℤ :=
  if s 2 = 2 then !![1,1;1,-1]
  else if s 1 = 1 then !![1,1;-2,0]
  else !![-2,0;1,1]

private theorem transposition_basis : ∀ s : S, s ≠ 1 → s * s = 1 →
    (std s).det = -1 ∧ (reflectionBasis s).det ≠ 0 ∧
    std s * reflectionBasis s = reflectionBasis s * !![1,0;0,-1] := by
  simp only [Matrix.det_fin_two]
  decide +kernel

set_option synthInstance.maxSize 512 in
private theorem transposition_centralizer : ∀ s u : S, s ≠ 1 → s * s = 1 →
    u * s * u⁻¹ = s → u = 1 ∨ u = s := by decide +kernel

variable (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(23 : ℤ)})]

theorem decomposition23 :
    ∃ t : G, t ∈ Q.inertia G ∧ t ≠ 1 ∧ t * t = 1 ∧
      ∀ g ∈ MulAction.stabilizer G Q, g = 1 ∨ g = t := by
  obtain ⟨t,ht,hu⟩ := (Nat.card_eq_two_iff' (1 : Q.inertia G)).mp (inertia_card_23 Q)
  have hn : (t : G) ≠ 1 := fun h => ht (Subtype.ext h)
  have hi : t⁻¹ = t := hu _ (inv_ne_one.mpr ht)
  have hs : (t : G) * t = 1 := by
    exact congrArg Subtype.val (show t * t = 1 by exact (congrArg (t * ·) hi.symm).trans (mul_inv_cancel _))
  refine ⟨t,t.property,hn,hs,fun g hg => ?_⟩
  have hc : g * t.val * g⁻¹ ∈ Q.inertia G := by
    have e := Ideal.inertia_smul g Q
    rw [MulAction.mem_stabilizer_iff.mp hg] at e
    apply e.ge
    exact ⟨t.val,t.property,rfl⟩
  have hu' : g * t.val * g⁻¹ = t.val := by
    refine congrArg Subtype.val (hu ⟨_,hc⟩ ?_)
    intro he
    have h : g * t.val * g⁻¹ = 1 := congrArg Subtype.val he
    rw [mul_inv_eq_iff_eq_mul,one_mul] at h
    exact hn (mul_left_cancel (h.trans (mul_one g).symm))
  have hp : perm t.val ≠ 1 := fun h => hn (perm_bij.1 (h.trans (map_one perm).symm))
  rcases transposition_centralizer (perm t.val) (perm g) hp
      (by rw [← map_mul,hs,map_one]) (by rw [← map_inv,← map_mul,← map_mul,hu']) with h|h
  · exact Or.inl (perm_bij.1 (h.trans (map_one perm).symm))
  · exact Or.inr (perm_bij.1 h)

private theorem transposition_parameter (t : G) (hn : t ≠ 1) (hs : t * t = 1) :
    LinearMap.det (rho t) = -1 ∧ ∃ B : V ≃ₗ[ℂ] V,
      (∀ x, B x = ((Int.castRingHom ℂ).mapMatrix (reflectionBasis (perm t))).mulVec x) ∧
      ∀ x : V, rho t (B x) = B ![x 0, -x 1] := by
  have hp : perm t ≠ 1 := fun h => hn (perm_bij.1 (h.trans (map_one perm).symm))
  obtain ⟨hd,hb,ha⟩ := transposition_basis (perm t) hp (by rw [← map_mul,hs,map_one])
  let D : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℂ :=
    (Int.castRingHom ℂ).mapMatrix
  constructor
  · change LinearMap.det (D (std (perm t))).toLin' = -1
    unfold D
    rw [LinearMap.det_toLin',← RingHom.map_det,hd]
    simp
  have hi : IsUnit (D (reflectionBasis (perm t))) := by
    unfold D
    rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det,isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr hb
  obtain ⟨h⟩ := hi.nonempty_invertible
  refine ⟨Matrix.toLinearEquiv' _ h,fun _ => rfl,fun x => ?_⟩
  have hd' : (D !![1,0;0,-1]).mulVec x = ![x 0,-x 1] := by
    funext j
    fin_cases j <;> simp [D,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  change (D (std (perm t))).mulVec ((D (reflectionBasis (perm t))).mulVec x) =
    (D (reflectionBasis (perm t))).mulVec ![x 0,-x 1]
  rw [Matrix.mulVec_mulVec,← map_mul,ha,map_mul,← Matrix.mulVec_mulVec,hd']

/-- The restriction to the decomposition group above 23 is the sum
of the trivial character and the determinant.  The latter is ramified
and the first coordinate alone is fixed by inertia. -/
theorem ramified_parameter :
    MulAction.stabilizer G Q = Q.inertia G ∧
    ∃ (t : G) (B : V ≃ₗ[ℂ] V), t ∈ Q.inertia G ∧ LinearMap.det (rho t) = -1 ∧
      (∀ x, B x = ((Int.castRingHom ℂ).mapMatrix (reflectionBasis (perm t))).mulVec x) ∧
      (∀ g ∈ MulAction.stabilizer G Q, ∀ x : V,
        rho g (B x) = B ![x 0, LinearMap.det (rho g) * x 1]) ∧
      (∀ x : V, Fixed Q (B x) ↔ x 1 = 0) := by
  obtain ⟨t,ht,hn,hs,hg⟩ := decomposition23 Q
  obtain ⟨hd,B,hB,hact⟩ := transposition_parameter t hn hs
  have hsub : MulAction.stabilizer G Q ≤ Q.inertia G := by
    intro g he
    rcases hg g he with rfl|rfl
    · exact (Q.inertia G).one_mem
    · exact ht
  refine ⟨le_antisymm hsub Q.inertia_le_stabilizer,t,B,ht,hd,hB,?_,?_⟩
  · intro g he x
    rcases hg g he with rfl|rfl
    · simp [funext_iff,Fin.forall_fin_two]
    · rw [hact,hd,neg_one_mul]
  · intro x
    constructor
    · intro h
      have hh := B.injective ((hact x).symm.trans (h t ht))
      exact CharZero.neg_eq_self_iff.mp (congrFun hh 1)
    · intro h g he
      rcases hg g (Q.inertia_le_stabilizer he) with rfl|rfl
      · rw [map_one]; rfl
      rw [hact]
      congr 1
      funext i
      fin_cases i <;> simp [h]

end
end Level23.Artin
