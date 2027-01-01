module
public import Level23.AdelicEigen

/-!
Prime Hecke cosets with a fixed level frame. At a good prime the last
representative is adjusted on the left by a diamond matrix. All corrected
matrices have first column (1,0) modulo 23, also at the bad prime.
-/
@[expose] public section
open NumberField UpperHalfPlane CongruenceSubgroup OMA.P_mo_398280_R1_H4 OMA.Mo131814
open scoped MatrixGroups Classical
namespace Level23.Adelic.Orbit
noncomputable section

variable (p : ℕ) (hp : p.Prime)

include hp in
theorem diamond_exists : ∃ γ : SL(2, ℤ), γ ∈ Gamma0 23 ∧
    (p ≠ 23 → (γ 1 1 : ZMod 23) = p) := by
  by_cases hn : p = 23
  · exact ⟨1, (Gamma0 23).one_mem, fun h ↦ (h hn).elim⟩
  have hc : Nat.Coprime p 23 := (Nat.coprime_primes hp (by decide)).mpr hn
  obtain ⟨a,b,h⟩ := Nat.isCoprime_iff_coprime.mpr hc
  have he : a * (p : ℤ) - (-b) * 23 = 1 := by simpa [sub_eq_add_neg] using h
  refine ⟨mkSL a (-b) 23 p he, Gamma0_mem.mpr ?_, fun _ ↦ ?_⟩
  · change ((23 : ℤ) : ZMod 23) = 0
    decide
  · change ((p : ℤ) : ZMod 23) = _
    simp

def diamond : Option (Fin p) → SL(2, ℤ)
  | none => (diamond_exists p hp).choose
  | some _ => 1

theorem diamond_mem (i : Option (Fin p)) : diamond p hp i ∈ Gamma0 23 := by
  cases i
  · exact (diamond_exists p hp).choose_spec.1
  · exact (Gamma0 23).one_mem

theorem diamond_d (h : p ≠ 23) : (diamond p hp none 1 1 : ZMod 23) = p :=
  (diamond_exists p hp).choose_spec.2 h

def rep (i : Option (Fin p)) := modRat (diamond p hp i) * heckeQ p hp i
def finiteRep (i : Option (Fin p)) := qFinite (rep p hp i)
def intRep (i : Option (Fin p)) := (diamond p hp i : MatZ) * heckeRep p i

theorem rep_val (i : Option (Fin p)) :
    (rep p hp i).val = (Int.castRingHom ℚ).mapMatrix (intRep p hp i) := by
  rw [rep,Units.val_mul,modRat,Matrix.SpecialLinearGroup.mapGL_coe_matrix,intRep,
    RingHom.mapMatrix_apply, Matrix.map_mul]
  rfl

theorem rep_pos (i : Option (Fin p)) : 0 < (qReal (rep p hp i)).det.val := by
  rw [rep, map_mul, qReal_modRat, map_mul, mod_det, one_mul]
  exact heckeR_pos p hp i

private theorem det_mod (γ : SL(2, ℤ)) (hg : γ ∈ Gamma0 23) :
    (γ 0 0 : ZMod 23) * γ 1 1 = 1 := by
  have hd := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at hd
  have h := congrArg (fun x : ℤ ↦ (x : ZMod 23)) hd
  push_cast at h
  simpa [Gamma0_mem.mp hg] using h

theorem intRep_col (i : HeckeIndices p) :
    (intRep p hp i.val 0 0 : ZMod 23) = 1 ∧ (intRep p hp i.val 1 0 : ZMod 23) = 0 := by
  rcases i with ⟨_|b,hi⟩
  · have hn : p ≠ 23 := by simpa [heckeAllowed] using hi
    have hg := diamond_mem p hp none
    have hd := det_mod _ hg
    rw [diamond_d p hp hn] at hd
    simp [intRep, Matrix.mul_apply, Fin.sum_univ_two, heckeRep, Gamma0_mem.mp hg, hd]
  · simp [intRep, diamond, heckeRep]

theorem corrected_route (γ : SL(2, ℤ)) (hg : γ ∈ Gamma1 23) :
    ∃ σ : Equiv.Perm (HeckeIndices p), ∀ i : HeckeIndices p, ∃ δ ∈ Gamma1 23,
      intRep p hp i.val * (γ : MatZ) = (δ : MatZ) * intRep p hp (σ i).val := by
  obtain ⟨σ,hσ⟩ := hecke_permutation p hp γ (Gamma1_in_Gamma0 _ hg)
  refine ⟨σ, fun i ↦ ?_⟩
  obtain ⟨δ,hδ,he⟩ := hσ i
  let τ := diamond p hp i.val * δ * (diamond p hp (σ i).val)⁻¹
  have hτ : τ ∈ Gamma0 23 := (Gamma0 23).mul_mem
    ((Gamma0 23).mul_mem (diamond_mem _ _ _) hδ)
    ((Gamma0 23).inv_mem (diamond_mem _ _ _))
  have eq : intRep p hp i.val * (γ : MatZ) = (τ : MatZ) * intRep p hp (σ i).val := by
    unfold intRep
    rw [mul_assoc, he, ← mul_assoc, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, show τ * diamond p hp (σ i).val =
        diamond p hp i.val * δ by simp [τ]]
  refine ⟨τ,?_,eq⟩
  have h := congrArg (fun X : MatZ ↦ (X 0 0 : ZMod 23)) eq
  have h00 : (τ 0 0 : ZMod 23) = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, (Gamma1_mem _ _).mp hg |>.1,
      (Gamma1_mem _ _).mp hg |>.2.2, (intRep_col p hp i).1,
      (intRep_col p hp (σ i)).1, (intRep_col p hp (σ i)).2] using h.symm
  exact (Gamma1_mem _ _).mpr ⟨h00, by simpa [h00] using det_mod _ hτ, Gamma0_mem.mp hτ⟩

def Routes (k : G F) := ∃ σ : Equiv.Perm (HeckeIndices p), ∀ i : HeckeIndices p,
  finiteRep p hp i.val * k * (finiteRep p hp (σ i).val)⁻¹ ∈ K1

theorem route_mod (γ : SL(2, ℤ)) (hg : γ ∈ Gamma1 23) :
    Routes p hp (qFinite (modRat γ)) := by
  obtain ⟨σ,hσ⟩ := corrected_route p hp γ hg
  refine ⟨σ, fun i ↦ ?_⟩
  obtain ⟨δ,hδ,he⟩ := hσ i
  have hr : rep p hp i.val * modRat γ = modRat δ * rep p hp (σ i).val := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, rep_val, rep_val]
    have h := congrArg (fun A : MatZ ↦ (Int.castRingHom ℚ).mapMatrix A) he
    rw [map_mul, map_mul] at h
    exact h
  unfold finiteRep
  rw [← map_mul, hr, map_mul, mul_inv_cancel_right]
  exact mod_K1 _ hδ

theorem route_mul {k l : G F} (h : Routes p hp k) (h' : Routes p hp l) : Routes p hp (k*l) := by
  obtain ⟨σ,hσ⟩ := h
  obtain ⟨τ,hτ⟩ := h'
  refine ⟨σ.trans τ, fun i ↦ ?_⟩
  have he := K1.mul_mem (hσ i) (hτ (σ i))
  convert he using 1
  rw [Equiv.trans_apply]
  group

end
end Level23.Adelic.Orbit
