module
public import Level23.ConductorOdd

/-! A repeated polynomial root at a prime unramified in the splitting field. -/
@[expose] public section
open NumberField
namespace Level23.Artin.CubicFamily
noncomputable section

def example115 : Parameter := ⟨115, 57, rfl⟩

theorem factor115 : (11 : ℤ)^2 * (-2951) = Δ example115 := by decide

theorem squarefree115 : Squarefree (-2951 : ℤ) := by
  rw [← Int.squarefree_natAbs]
  change Squarefree (13 * 227 : ℕ)
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 13 227)).mpr
    ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 227).squarefree⟩

theorem conductor115 : IsArtinConductor (rep example115) 2951 :=
  conductor_factor example115 factor115 squarefree115

theorem root115 : (9 : ZMod 11)^3 - 9 - 115 = 0 ∧
    3 * (9 : ZMod 11)^2 - 1 = 0 ∧ 6 * (9 : ZMod 11) ≠ 0 := by decide

theorem inertia115 (Q : Ideal (𝓞 (L example115))) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(11 : ℤ)})] :
    Q.inertia Gal(L example115/ℚ) = ⊥ := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  by_contra h
  exact (by decide : ¬ (11 : ℕ) ∣ 2951)
    ((ramified_iff_factor example115 factor115 squarefree115 11 Q).mp h)

end
end Level23.Artin.CubicFamily
