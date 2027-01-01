module
public import Level23.UnitaryProject
public import Level23.HardyOrbit

/-! The two commuting factors at infinity and the finite adeles. -/
@[expose] public section
namespace Level23.Adelic.Automorphic
noncomputable section

open Form

theorem real_support : Form.LocalSupport realInc.range := by
  refine ⟨fun g => Or.inl ⟨g,rfl⟩,?_⟩
  intro k
  refine ⟨1,by simp,?_⟩
  rintro s ⟨a,rfl⟩
  simp only [Subgroup.coe_one,map_one,inv_one,one_mul]
  exact inc_commutes a k

theorem finite_support : Form.LocalSupport inc.range := by
  apply Form.LocalSupport.finite
  · rintro s ⟨k,rfl⟩ g
    exact (inc_commutes g k).symm
  · intro k
    exact ⟨k,⟨k,rfl⟩,by simp⟩

end
end Level23.Adelic.Automorphic
