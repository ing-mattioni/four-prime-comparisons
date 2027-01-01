module
public import Level23.FamAdeleProperties
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! CRT representatives for local components at a squarefree level. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter Matrix.GeneralLinearGroup
open scoped Classical
namespace Level23.Adelic.LevelN
noncomputable section
local instance (v : Place) : Fact (prime v).Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

private theorem residue_bound {p : ℕ} [Fact p.Prime] (x : ℤ_[p])
    (hx : PadicInt.toZMod x = 0) : ‖(x : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ := by
  change x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) at hx
  rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at hx
  obtain ⟨y,rfl⟩ := hx
  rw [PadicInt.coe_mul,PadicInt.coe_natCast,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) y.2

private theorem mod_bound (w : Place) {x y k : ℕ} (h : x ≡ y [MOD k]) :
    ‖(x : localRing w) - y‖ ≤ ‖(k : localRing w)‖ := by
  have hk : (k : ℤ) ∣ ((x : ℤ) - y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
      sub_eq_zero,(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
  obtain ⟨a,ha⟩ := hk
  have hh := congrArg (Int.cast (R := localRing w)) ha
  push_cast at hh
  rw [hh,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)

theorem local_crt (v : Place) {k : ℕ} (hc : (prime v).Coprime k)
    (a : ZMod (prime v)) (b : ℕ) :
    ∃ d : ℕ, (d : ZMod (prime v)) = a ∧ d ≡ b [MOD k] ∧
      ∀ w : Place, w ≠ v → ‖(d : localRing w) - b‖ ≤ ‖((prime v*k : ℕ) : localRing w)‖ := by
  obtain ⟨d,hd,hb⟩ := Nat.chineseRemainder hc a.val b
  refine ⟨d,by rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hd,ZMod.natCast_zmod_val],
    hb,fun w hw => ?_⟩
  rw [Nat.cast_mul,norm_mul,other_norm hw,one_mul]
  exact mod_bound _ hb

theorem norm_level (v : Place) {k : ℕ} (hc : (prime v).Coprime k) :
    ‖((prime v*k : ℕ) : localRing v)‖ = ‖(prime v : localRing v)‖ := by
  rw [Nat.cast_mul,norm_mul,Padic.norm_natCast_eq_one_iff.mpr hc,mul_one]

/-- The nonzero residue of a finite local unit. -/
def unitResidue (v : Place) (r : (v.adicCompletion ℚ)ˣ) (hr : ‖pad v r.val‖ = 1) :
    ZMod (prime v) := PadicInt.toZMod ⟨pad v r.val,hr.le⟩

theorem unitResidue_ne_zero (v : Place) (r : (v.adicCompletion ℚ)ˣ) (hr : ‖pad v r.val‖ = 1) :
    unitResidue v r hr ≠ 0 := by
  intro h
  have h' : ‖pad v r.val‖ ≤ ‖(prime v : localRing v)‖ := residue_bound _ h
  rw [hr] at h'
  exact (not_lt.mpr h') Padic.norm_p_lt_one

theorem inverse_residue_bound (v : Place) (r : (v.adicCompletion ℚ)ˣ) (hr : ‖pad v r.val‖ = 1)
    (d : ℕ) (hd : (d : ZMod (prime v)) = (unitResidue v r hr)⁻¹) :
    ‖(d : localRing v) * pad v r.val - 1‖ ≤ ‖(prime v : localRing v)‖ := by
  let x : ℤ_[prime v] := ⟨pad v r.val,hr.le⟩
  have h : PadicInt.toZMod ((d : ℤ_[prime v])*x - 1) = 0 := by
    rw [map_sub,map_mul,map_natCast,map_one,hd,show PadicInt.toZMod x = unitResidue v r hr from rfl,
      inv_mul_cancel₀ (unitResidue_ne_zero v r hr),sub_self]
  simpa only [PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_natCast,
    PadicInt.coe_one] using residue_bound _ h

theorem unit_residue_surjective (v : Place) (a : ZMod (prime v)) (ha : a ≠ 0) :
    ∃ (r : (v.adicCompletion ℚ)ˣ) (hr : ‖pad v r.val‖ = 1), unitResidue v r hr = a := by
  have hn : ‖(a.val : localRing v)‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff,(Rat.HeightOneSpectrum.primesEquiv v).property.coprime_iff_not_dvd,
      ← ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val]
    exact ha
  have h : (a.val : v.adicCompletion ℚ) ≠ 0 := by
    intro he
    have hh := congrArg (pad v) he
    rw [map_natCast,map_zero] at hh
    rw [hh,norm_zero] at hn
    exact zero_ne_one hn
  let r := Units.mk0 _ h
  have he : pad v r.val = (a.val : localRing v) := map_natCast _ _
  have hr : ‖pad v r.val‖ = 1 := by rw [he,hn]
  refine ⟨r,hr,?_⟩
  have hx : (⟨pad v r.val,hr.le⟩ : ℤ_[prime v]) = (a.val : ℤ_[prime v]) := by
    apply Subtype.ext
    exact he.trans (PadicInt.coe_natCast _).symm
  rw [unitResidue,hx]
  exact (map_natCast (PadicInt.toZMod : ℤ_[prime v] →+* ZMod (prime v)) a.val).trans (ZMod.natCast_zmod_val a)

end
end Level23.Adelic.LevelN
