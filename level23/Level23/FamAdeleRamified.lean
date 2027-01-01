module
public import Level23.FamAdeleResidue
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! At an odd squarefree level the local Jacobi character on each ramified
unit group is exactly the Legendre symbol of the residue. Its value at the
rational uniformizer p is the complementary Jacobi symbol (p | N / p). -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter Matrix.GeneralLinearGroup
open scoped Classical
namespace Level23.Adelic.LevelN
noncomputable section
local instance (v : Place) : Fact (prime v).Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

private theorem jacobi_mod {M : ℕ} {a b : ℤ} (h : (a : ZMod M) = b) :
    jacobiSym a M = jacobiSym b M :=
  jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' _ _ _).mp h)

private theorem jacobi_inv {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    {d : ℕ} (hd : (d : ZMod p) = a⁻¹) :
    jacobiSym d p = legendreSym p a.val := by
  rw [jacobiSym.legendreSym.to_jacobiSym]
  have h : jacobiSym (d * (a.val : ℤ)) p = jacobiSym 1 p :=
    jacobi_mod (by rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,hd,ZMod.natCast_zmod_val,
      inv_mul_cancel₀ ha,Int.cast_one])
  rw [jacobiSym.mul_left,jacobiSym.one_left] at h
  rcases jacobiSym.trichotomy (a.val : ℤ) p with hz|ho|hm
  · rw [hz,mul_zero] at h
    exact (zero_ne_one h).elim
  · rw [ho,mul_one] at h
    exact h.trans ho.symm
  · rw [hm,mul_neg_one] at h
    rw [hm,← h,neg_neg]

private theorem jacobi_nat_congr {k d b : ℕ} (hd : d ≡ b [MOD k]) :
    jacobiSym d k = jacobiSym b k :=
  jacobi_mod (by rw [Int.cast_natCast,Int.cast_natCast,(ZMod.natCast_eq_natCast_iff _ _ _).mpr hd])

variable {N : ℕ} [NeZero N] {f : Form N} {χ : DirichletCharacter ℂ N}
variable (hf : f ≠ 0) (hχ : HasCharacter f χ) (hj : ∀ a : ℤ, χ a = (jacobiSym a N : ℂ))
  (hs : Squarefree N)

include hj hs in
theorem omega_ramified_units (v : Place) (hv : prime v ∣ N)
    (r : (v.adicCompletion ℚ)ˣ) (hr : ‖pad v r.val‖ = 1) :
    omega hf hχ (IdeleClassGroup.ofAdicCompletion ℤ ℚ v r) =
      (legendreSym (prime v) (unitResidue v r hr).val : ℂ) := by
  let k := N / prime v
  have he : N = prime v * k := (Nat.mul_div_cancel' hv).symm
  have hk : k ≠ 0 := fun h => NeZero.ne N (he.trans (by rw [h,mul_zero]))
  have hc : (prime v).Coprime k := Nat.coprime_of_squarefree_mul (he ▸ hs)
  obtain ⟨d,hd,hb,hw⟩ := local_crt v hc (unitResidue v r hr)⁻¹ 1
  rw [omega_units hf hχ v r hr (d : ℤ) ?_ ?_,hj]
  · have hh := congrArg (jacobiSym (d : ℤ)) he
    rw [hh,jacobiSym.mul_right' _ (Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero hk,
      jacobi_inv (unitResidue_ne_zero v r hr) hd,jacobi_nat_congr hb,
      Nat.cast_one,jacobiSym.one_left,mul_one]
  · intro _
    rw [Int.cast_natCast,he,norm_level v hc]
    exact inverse_residue_bound v r hr d hd
  · intro w hw' _
    rw [Int.cast_natCast,he]
    simpa only [Nat.cast_one] using hw w hw'

include hj hs in
theorem omega_ramified_prime (v : Place) (hv : prime v ∣ N) :
    omega hf hχ (IdeleClassGroup.ofAdicCompletion ℤ ℚ v (localPrime v)) =
      (jacobiSym (prime v) (N / prime v) : ℂ) := by
  let k := N / prime v
  have he : N = prime v * k := (Nat.mul_div_cancel' hv).symm
  have hk : k ≠ 0 := fun h => NeZero.ne N (he.trans (by rw [h,mul_zero]))
  have hc : (prime v).Coprime k := Nat.coprime_of_squarefree_mul (he ▸ hs)
  obtain ⟨d,hd,hb,hw⟩ := local_crt v hc 1 (prime v)
  rw [omega_prime_residue hf hχ v d ?_ ?_,hj]
  · have hh := congrArg (jacobiSym (d : ℤ)) he
    have h1 : jacobiSym d (prime v) = jacobiSym 1 (prime v) :=
      jacobi_mod (by rw [Int.cast_natCast,Int.cast_one,hd])
    rw [hh,jacobiSym.mul_right' _ (Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero hk,
      h1,jacobiSym.one_left,one_mul,jacobi_nat_congr hb]
  · intro _
    rw [Int.cast_natCast,he,norm_level v hc]
    have hm : PadicInt.toZMod ((d : ℤ_[prime v]) - 1) = 0 := by
      rw [map_sub,map_natCast,map_one,hd,sub_self]
    have h' : (d : ℤ_[prime v]) - 1 ∈
        RingHom.ker (PadicInt.toZMod : ℤ_[prime v] →+* ZMod (prime v)) := hm
    rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at h'
    obtain ⟨y,hy⟩ := h'
    have hh := congrArg (fun z : ℤ_[prime v] => (z : localRing v)) hy
    simp only [PadicInt.coe_sub,PadicInt.coe_one,PadicInt.coe_natCast,PadicInt.coe_mul] at hh
    rw [hh,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) y.2
  · intro w hw' _
    rw [Int.cast_natCast,he]
    exact hw w hw'

include hj hs in
theorem omega_ramified (ho : Odd N) (v : Place) (hv : prime v ∣ N) :
    ∃ r : (v.adicCompletion ℚ)ˣ, ‖pad v r.val‖ = 1 ∧
      omega hf hχ (IdeleClassGroup.ofAdicCompletion ℤ ℚ v r) = -1 := by
  have hp : prime v ≠ 2 := by
    intro he
    rw [he] at hv
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hv)
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F := ZMod (prime v))
    (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨r,hr,he⟩ := unit_residue_surjective v a (by rintro rfl; exact ha IsSquare.zero)
  refine ⟨r,hr,?_⟩
  have hz : jacobiSym a.val (prime v) = -1 := by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact ha
  rw [omega_ramified_units hf hχ hj hs v hv r hr,he,
    jacobiSym.legendreSym.to_jacobiSym,hz,Int.cast_neg,Int.cast_one]

structure RamifiedProperties (N : ℕ) (ω : IdeleClassGroup ℤ ℚ →ₜ* ℂ) : Prop where
  units : ∀ (v : Place), prime v ∣ N → ∀ (r : (v.adicCompletion ℚ)ˣ) (hr : ‖pad v r.val‖ = 1),
    ω (IdeleClassGroup.ofAdicCompletion ℤ ℚ v r) =
      (legendreSym (prime v) (unitResidue v r hr).val : ℂ)
  uniformizer : ∀ (v : Place), prime v ∣ N →
    ω (IdeleClassGroup.ofAdicCompletion ℤ ℚ v (localPrime v)) =
      (jacobiSym (prime v) (N / prime v) : ℂ)
  nontrivial : ∀ (v : Place), prime v ∣ N → ∃ r : (v.adicCompletion ℚ)ˣ, ‖pad v r.val‖ = 1 ∧
    ω (IdeleClassGroup.ofAdicCompletion ℤ ℚ v r) = -1

include hj hs in
theorem ramified (ho : Odd N) : RamifiedProperties N (omega hf hχ) :=
  ⟨omega_ramified_units hf hχ hj hs,omega_ramified_prime hf hχ hj hs,
    omega_ramified hf hχ hj hs ho⟩

end
end Level23.Adelic.LevelN
