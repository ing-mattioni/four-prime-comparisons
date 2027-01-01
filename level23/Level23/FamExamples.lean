module
public import Level23.FamClassical
public import Level23.AllPositive

/-! The eta specialization and a prime of nonmaximal index. -/
@[expose] public section
open UpperHalfPlane OMA.Mo131814
namespace Level23.Artin.CubicFamily
noncomputable section

def first : Parameter := ⟨1,odd_one⟩

theorem first_disc : disc first = -23 := by
  refine Lattice.discriminant_eq first (a := 1) (by decide) ?_
  rw [← Int.squarefree_natAbs]
  exact (by decide : Nat.Prime 23).squarefree

theorem first_code (p : ℕ) [hp : Fact p.Prime] :
    code first (disc first) p = primeRoots p := by
  rw [first_disc,code,dite_eq_left hp.out,primeRoots_eq]
  have h : Δ first = -23 := by decide
  rw [h]
  by_cases hd : p ∣ (-23 : ℤ).natAbs
  · have := (Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 23)).mp hd
    subst p
    rw [ite_eq_left hd,ramified.2]
  rw [ite_eq_right hd,ite_eq_right hd]
  simp [rootsMod,rootCount,first]

theorem first_coeff (n : ℕ) : fourier first (disc first) n = fromRoots n := by
  by_cases hn : n = 0
  · simp [hn,fromRoots,fourier_zero]
  rw [fourier_prod _ _ hn,fromRoots,ite_eq_right hn]
  refine Finset.prod_congr rfl fun p hp => ?_
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [first_code]

theorem first_eta (z : ℍ) :
    formFun first z = ModularForm.eta (z : ℂ) * ModularForm.eta (23 * (z : ℂ)) := by
  apply (theta_sum first (disc first) z).unique
  simpa only [first_coeff,smul_eq_mul,qOne] using eta_series_from_roots z

theorem corrected115 :
    level example115 = 2951 ∧ code example115 (disc example115) 11 = 1 ∧
    (qExpansion 1 (formFun example115)).coeff 11 = 0 ∧
    (qExpansion 1 (formFun example115)).coeff 121 = 1 := by
  have hp : Nat.Prime 11 := by decide
  have hd : disc example115 = -2951 := Lattice.discriminant_eq example115 factor115 squarefree115
  have hc : code example115 (disc example115) 11 = 1 := by
    rw [hd,code,dite_eq_left hp,ite_eq_right (by decide),ite_eq_left (by decide),
      ite_eq_right nonsquare115]
  refine ⟨(Lattice.conductor_discr example115).unique conductor115,hc,?_,?_⟩
  · change (qExpansion 1 (theta example115 (disc example115))).coeff 11 = 0
    rw [theta_qexpansion,fourier_prime _ _ hp,hc]
    norm_num
  · change (qExpansion 1 (theta example115 (disc example115))).coeff 121 = 1
    rw [theta_qexpansion,show 121 = (11:ℕ)^2 from rfl,fourier_power _ _ hp,hc]
    norm_num [localTerm]

end
end Level23.Artin.CubicFamily

namespace Level23.Artin.CubicFamily
noncomputable section
open UpperHalfPlane

def example127 : Parameter := ⟨127, 63, rfl⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem factor127 : (11 : ℤ)^2 * (-3599) = Δ example127 := by decide

theorem squarefree127 : Squarefree (-3599 : ℤ) := by
  rw [← Int.squarefree_natAbs]
  change Squarefree (59 * 61 : ℕ)
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 59 61)).mpr
    ⟨(by norm_num : Nat.Prime 59).squarefree, (by norm_num : Nat.Prime 61).squarefree⟩

/-- Two distinct roots of the reduced polynomial for each parameter at 11,
but two different Fourier coefficients, neither equal to 2 - 1. -/
theorem contrast_index :
    rootsMod example115 11 = 2 ∧ rootsMod example127 11 = 2 ∧
    (qExpansion 1 (formFun example115)).coeff 11 = 0 ∧
    (qExpansion 1 (formFun example127)).coeff 11 = 2 := by
  have hp : Nat.Prime 11 := by decide
  have hd : disc example127 = -3599 := Lattice.discriminant_eq example127 factor127 squarefree127
  have hr : IsSquare (((-3599 : ℤ) : ZMod 11)) := ⟨3,by decide⟩
  have hc : code example127 (disc example127) 11 = 3 := by
    rw [hd,code,dite_eq_left hp,ite_eq_right (by decide),ite_eq_left (by decide),ite_eq_left hr]
  refine ⟨by decide +kernel,by decide +kernel,corrected115.2.2.1,?_⟩
  change (qExpansion 1 (theta example127 (disc example127))).coeff 11 = 2
  rw [theta_qexpansion,fourier_prime _ _ hp,hc]
  norm_num

end
end Level23.Artin.CubicFamily
