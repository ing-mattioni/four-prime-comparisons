module
public import Level23.HeckeOrbit
public import Mathlib.GroupTheory.DoubleCoset

/-!
The fixed translates give each coset of a single double coset once.
The double coset is that of diag(1,p)⁻¹ in the finite adelic group.
-/
@[expose] public section
open NumberField UpperHalfPlane CongruenceSubgroup OMA.P_mo_398280_R1_H4 OMA.Mo131814
open scoped MatrixGroups Classical
namespace Level23.Adelic.Orbit
noncomputable section

variable (p : ℕ) (hp : p.Prime)

def base : HeckeIndices p := ⟨some ⟨0,hp.pos⟩,Or.inr rfl⟩

private theorem to_index (i : HeckeIndices p) : ∃ γ ∈ Gamma1 23, ∃ δ : SL(2, ℤ),
    intRep p hp (base p hp).val * (γ : MatZ) = (δ : MatZ) * heckeRep p i.val := by
  rcases i with ⟨_|j,hi⟩
  · have hn : p ≠ 23 := by simpa [heckeAllowed] using hi
    have hc : Nat.Coprime p 23 := (Nat.coprime_primes hp (by decide)).mpr hn
    obtain ⟨a,b,h⟩ := Nat.isCoprime_iff_coprime.mpr hc
    have he : a * (p : ℤ) - (-b) * 23 = 1 := by simpa [sub_eq_add_neg] using h
    let γ := mkSL (a*p) (-b) 23 1 (by simpa using he)
    refine ⟨γ,(Gamma1_mem _ _).mpr ?_,mkSL a (-b) 23 p he,?_⟩
    · have h' := congrArg (fun z : ℤ ↦ (z : ZMod 23)) he
      simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_one] at h'
      have hz : (23 : ZMod 23) = 0 := by decide
      simpa [γ,mkSL,hz] using h'
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [intRep,base,diamond,heckeRep,γ,mkSL,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
  · refine ⟨mkSL 1 j.val 0 1 (by simp), (Gamma1_mem _ _).mpr ?_,1,?_⟩
    · simp [mkSL]
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [intRep,base,diamond,heckeRep,mkSL,Matrix.mul_apply,Fin.sum_univ_two]

theorem transitive (i : HeckeIndices p) :
    ∃ k ∈ K1, finiteRep p hp (base p hp).val * k * (finiteRep p hp i.val)⁻¹ ∈ K1 := by
  obtain ⟨γ,hγ,δ,he⟩ := to_index p hp i
  obtain ⟨σ,hσ⟩ := corrected_route p hp γ hγ
  obtain ⟨τ,hτ,he'⟩ := hσ (base p hp)
  have heq : i.val = (σ (base p hp)).val := by
    apply hecke_rep_unique p hp (δ⁻¹ * τ * diamond p hp (σ (base p hp)).val)
    calc
      heckeRep p i.val = (↑δ⁻¹ : MatZ) * ((δ : MatZ) * heckeRep p i.val) := by
        rw [←mul_assoc, ←Matrix.SpecialLinearGroup.coe_mul]; simp
      _ = _ := by
        rw [←he,he',intRep,←mul_assoc,←mul_assoc,←Matrix.SpecialLinearGroup.coe_mul,
          ←Matrix.SpecialLinearGroup.coe_mul]
  have hr : rep p hp (base p hp).val * modRat γ = modRat τ * rep p hp (σ (base p hp)).val := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, rep_val, rep_val]
    have h := congrArg (fun A : MatZ ↦ (Int.castRingHom ℚ).mapMatrix A) he'
    rw [map_mul, map_mul] at h
    exact h
  refine ⟨_,mod_K1 _ hγ,?_⟩
  unfold finiteRep
  rw [heq, ← map_mul, hr, map_mul, mul_inv_cancel_right]
  exact mod_K1 _ hτ

theorem base_matrix :
    (finiteRep p hp (base p hp).val).val = !![1, 0; 0, (p : F)] := by
  ext i j
  simp [base,some_val]

/-- Every element of the double coset has a unique decomposition modulo
the level group on the right, with the displayed representatives. -/
theorem double_coset (x : G F) :
    x ∈ DoubleCoset.doubleCoset (finiteRep p hp (base p hp).val)⁻¹ K1 K1 ↔
      ∃! i : HeckeIndices p, finiteRep p hp i.val * x ∈ K1 := by
  rw [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨σ,hσ⟩ := permutation p hp a ha
    let i := σ.symm (base p hp)
    have h := hσ i
    rw [show σ i = base p hp from σ.apply_symm_apply _] at h
    have hi : finiteRep p hp i.val * (a * (finiteRep p hp (base p hp).val)⁻¹ * b) ∈ K1 := by
      rw [←mul_assoc,←mul_assoc]
      exact K1.mul_mem h hb
    refine ⟨i,hi,?_⟩
    intro j hj
    apply Subtype.ext
    apply distinct p hp
    convert K1.mul_mem hj (K1.inv_mem hi) using 1
    group
  · rintro ⟨i,hi,_⟩
    obtain ⟨k,hk,h⟩ := transitive p hp i
    refine ⟨_,K1.inv_mem hk,_,K1.mul_mem h hi,?_⟩
    group

end
end Level23.Adelic.Orbit
