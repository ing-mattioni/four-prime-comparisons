module
public import Level23.UniData
public import Level23.UniLocal

/-! Extract the local unitary central characters and conductors from a
global datum, without prescribing the value of a ramified uniformizer. -/
@[expose] public section
open NumberField IsDedekindDomain
open scoped Classical
namespace Level23.Adelic.Uniform
noncomputable section
local instance factUniSpec (w : Place) : Fact (prime w).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩

namespace Datum
variable (D : Datum) (v : Place)

theorem norm_at_bad (h : prime v ∣ D.N) :
    ‖(D.N : localRing v)‖ = ‖(prime v : localRing v)‖ := by
  obtain ⟨k,hk⟩ := h
  rw [hk]
  exact LevelN.norm_level v (Nat.coprime_of_squarefree_mul (hk ▸ D.squarefree))

theorem norm_at_good (h : ¬prime v ∣ D.N) : ‖(D.N : localRing v)‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr ((Rat.HeightOneSpectrum.primesEquiv v).property.coprime_iff_not_dvd.mpr h)

def localω : (localRing v)ˣ →* ℂ where
  toFun t := D.ω (IdeleClassGroup.ofAdicCompletion ℤ ℚ v (fromPadic v t))
  map_one' := by simp
  map_mul' t s := by simp

theorem localω_at (r : (v.adicCompletion ℚ)ˣ) :
    D.localω v (toPadic v r) = D.ω (IdeleClassGroup.ofAdicCompletion ℤ ℚ v r) := by
  have he : fromPadic v (toPadic v r) = r := Units.ext ((pad v).symm_apply_apply _)
  simp only [localω,MonoidHom.coe_mk,OneHom.coe_mk,he]

theorem localω_prime (hv : ¬prime v ∣ D.N) :
    D.localω v (uniformizer v) = D.χ (prime v) := by
  rw [← toPadic_localPrime,localω_at,D.props.prime v hv]

theorem localω_ramified (hv : prime v ∣ D.N) :
    D.localω v (uniformizer v) = (jacobiSym (prime v) (D.N / prime v) : ℂ) := by
  rw [← toPadic_localPrime,localω_at,D.ramified.uniformizer v hv]

@[instance_reducible] def spec : Spec v where
  bad := prime v ∣ D.N
  a := D.a (prime v)
  ω := D.localω v
  ω_norm t := D.props.unitary _
  ω_sq t := by
    have h := pow_orderOf_eq_one D.ω
    rw [D.props.order] at h
    exact DFunLike.congr_fun h (IdeleClassGroup.ofAdicCompletion ℤ ℚ v (fromPadic v t))
  ω_good hv t ht := by
    apply D.props.unramified hv
    change ‖(toPadic v (fromPadic v t)).val‖ = 1
    rw [toPadic_fromPadic,ht]
  ω_small t ht := by
    have hn : ‖pad v (fromPadic v t).val‖ = 1 := by
      change ‖(toPadic v (fromPadic v t)).val‖ = 1
      rw [toPadic_fromPadic,Principal.unit_of_small v t ht]
    change D.ω _ = 1
    rw [D.props.units v _ hn 1 _ (by intro w _ _; simp),Int.cast_one,map_one]
    intro hv
    rw [Int.cast_one,one_mul,D.norm_at_bad v hv,Padic.norm_p]
    change ‖(toPadic v (fromPadic v t)).val - 1‖ ≤ _
    rw [toPadic_fromPadic]
    simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (t.val - 1) 0).mp (by simpa using ht)
  ω_bad hv := by
    obtain ⟨r,hr,h⟩ := D.ramified.nontrivial v hv
    exact ⟨toPadic v r,hr,(D.localω_at v r).trans h⟩
  a_bad := D.bad_value _ (Rat.HeightOneSpectrum.primesEquiv v).property

end Datum
end
end Level23.Adelic.Uniform
