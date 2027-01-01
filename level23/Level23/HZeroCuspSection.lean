module
public import Level23.PeterssonL2

/-! The fundamental domain carries a measure-preserving right action after
returning each point to the domain. The lattice includes the powers of the
real scalar 2, which lie in the kernel of the chosen central character. -/
@[expose] public section
open NumberField MeasureTheory Matrix.GeneralLinearGroup
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Level23.Adelic.Automorphic
noncomputable section

def returnPoint (x : G A) : G A :=
  ((domain_section x).exists.choose : lattice).val * x

theorem returnPoint_mem (x : G A) : returnPoint x ∈ domain :=
  (domain_section x).exists.choose_spec

theorem returnPoint_eq {x : G A} (γ : lattice) (h : γ.val * x ∈ domain) :
    returnPoint x = γ.val * x := by
  have he := (domain_section x).unique (domain_section x).exists.choose_spec h
  exact congrArg (fun δ : lattice => δ.val * x) he

theorem returnPoint_self {x : G A} (hx : x ∈ domain) : returnPoint x = x :=
  (returnPoint_eq (1 : lattice) (by simpa using hx)).trans (one_mul x)

theorem returnPoint_left (γ : lattice) (x : G A) : returnPoint (γ.val * x) = returnPoint x := by
  let δ : lattice := (domain_section x).exists.choose
  have he : (δ * γ⁻¹).val * (γ.val * x) = returnPoint x := by
    change δ.val * γ.val⁻¹ * (γ.val * x) = δ.val * x
    group
  exact (returnPoint_eq _ (he.symm ▸ returnPoint_mem x : (δ * γ⁻¹).val * (γ.val * x) ∈ domain)).trans he

theorem returnPoint_measurable : Measurable returnPoint := by
  intro s hs
  have he : returnPoint ⁻¹' s = ⋃ γ : lattice, (γ.val * ·) ⁻¹' (s ∩ domain) := by
    ext x
    rw [Set.mem_iUnion]
    refine ⟨fun hx => ⟨(domain_section x).exists.choose,hx,returnPoint_mem x⟩, ?_⟩
    rintro ⟨γ,hx,hd⟩
    change returnPoint x ∈ s
    rwa [returnPoint_eq γ hd]
  rw [he]
  exact MeasurableSet.iUnion fun γ => (hs.inter domain_meas).preimage (measurable_const_mul _)

def sectionRight (g x : G A) : G A := returnPoint (x * g)

theorem sectionRight_mul (g h x : G A) :
    sectionRight (g*h) x = sectionRight h (sectionRight g x) := by
  let γ : lattice := (domain_section (x*g)).exists.choose
  change returnPoint (x * (g*h)) = returnPoint (γ.val * (x*g) * h)
  rw [mul_assoc,returnPoint_left,mul_assoc]

theorem sectionRight_preserving (g : G A) :
    MeasurePreserving (sectionRight g) volume23 volume23 := by
  have hm : Measurable (sectionRight g) := returnPoint_measurable.comp (measurable_mul_const g)
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  let μ : Measure (G A) := Measure.haar
  let _ := domain_section.unimodular μ domain_meas domain_finite
  have ht := (domain_section.translate g⁻¹).fd μ (domain_meas.preimage (measurable_mul_const g⁻¹))
  have hi (γ : lattice) : (fun x => γ • x) ⁻¹' (returnPoint ⁻¹' s) = returnPoint ⁻¹' s := by
    ext x
    change returnPoint (γ.val * x) ∈ s ↔ _
    rw [returnPoint_left]
    rfl
  have hid : s ∩ domain = returnPoint ⁻¹' s ∩ domain := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_preimage]
    by_cases h : x ∈ domain
    · rw [returnPoint_self h]
    · simp [h]
  rw [Measure.map_apply hm hs,volume23,Measure.restrict_apply (hs.preimage hm),
    Measure.restrict_apply hs,hid]
  refine Eq.trans ?_ (ht.measure_set_eq (domain_section.fd μ domain_meas)
    (hs.preimage returnPoint_measurable) hi)
  rw [← measure_preimage_mul_right μ g⁻¹ ((sectionRight g ⁻¹' s) ∩ domain)]
  congr 1
  ext x
  simp only [Set.mem_preimage,Set.mem_inter_iff,sectionRight,inv_mul_cancel_right]

end
end Level23.Adelic.Automorphic
