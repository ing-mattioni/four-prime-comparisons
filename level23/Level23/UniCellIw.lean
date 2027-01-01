module
public import Level23.UniCellLevel

/-! The two families of double cosets modulo the center at any place. -/
@[expose] public section
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
namespace Level23.Adelic.Uniform
noncomputable section

local instance factUniCellIw (v : Place) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

variable {v : Place} [Spec v]

private theorem align_left (i : Bool) (x : localRing v) (u : (localRing v)ˣ)
    (hx : if i then ‖x‖ < 1 else ‖x‖ ≤ 1) :
    ∃ (k : levelP v) (a b : (localRing v)ˣ),
      switchP v i * upper x * scale u 1 = k.val * scale a b * switchP v i := by
  cases i
  · exact ⟨⟨_,upper_levelP x (by simpa using hx)⟩,u,1,by simp [switchP]⟩
  · exact ⟨⟨_,lower_levelP x (by simpa using hx)⟩,1,u,by
      simp only [switchP,ite_true,weylP_upper,mul_assoc,weylP_scale]⟩

private theorem align_right (j : Bool) (x : localRing v)
    (hx : if j then ‖x‖ ≤ 1 else ‖x‖ < 1) :
    ∃ l : levelP v, lower x * switchP v j = switchP v j * l.val := by
  cases j
  · exact ⟨⟨_,lower_levelP x (by simpa using hx)⟩,by simp [switchP]⟩
  · exact ⟨⟨_,upper_levelP x (by simpa using hx)⟩,(weylP_upper x).symm⟩

private theorem align_diag (d a b : (localRing v)ˣ) (k : levelP v) :
    ∃ (r : (localRing v)ˣ) (n : ℤ) (l : levelP v),
      scalar2 d * k.val * scale a b = scalar2 r * l.val * scale (uniformizer v ^ n) 1 := by
  obtain ⟨t,n,ht,he⟩ := unit_zdecomposeP (a/b)
  refine ⟨d*b,n,⟨_,(levelP v).mul_mem k.property (scale_levelP t ht)⟩,?_⟩
  have hs : scale a b = scalar2 b * scale t 1 * scale (uniformizer v ^ n) 1 := by
    rw [scalar2_scaleP,mul_assoc,← scale_mulP,← scale_mulP,← he,mul_comm b (a/b),div_mul_cancel,
      one_mul,mul_one]
  rw [hs,map_mul,scalar2]
  simp only [mul_assoc]
  rw [← mul_assoc k.val,← Matrix.GeneralLinearGroup.scalar_commute b k.val,mul_assoc]

/-- With the center allowed, the $K_1$ double cosets are represented by
diagonal powers and by their translates by the Weyl element. -/
theorem iwahoriP (g : G (localRing v)) :
    ∃ (r : (localRing v)ˣ) (n : ℤ) (k l : levelP v) (w : Bool),
      g = scalar2 r * k.val * scale (uniformizer v ^ n) 1 * switchP v w * l.val := by
  obtain ⟨i,j,hd,hb,hc⟩ := iwahori_pivot g
  let m := switchP v i * g * switchP v j
  let d := Units.mk0 _ hd
  let x := m 0 1 / d.val
  let y := m 1 0 / d.val
  let u := m.det / d^2
  have hpos := norm_pos_iff.mpr d.ne_zero
  have hx : if i then ‖x‖ < 1 else ‖x‖ ≤ 1 := by
    simp only [x,norm_div,div_lt_iff₀ hpos,div_le_iff₀ hpos,one_mul]
    exact hb
  have hy : if j then ‖y‖ ≤ 1 else ‖y‖ < 1 := by
    simp only [y,norm_div,div_lt_iff₀ hpos,div_le_iff₀ hpos,one_mul]
    exact hc
  obtain ⟨k,a,b,hk⟩ := align_left i x u hx
  obtain ⟨l,hl⟩ := align_right j y hy
  obtain ⟨r,n,s,hs⟩ := align_diag d a b k
  refine ⟨r,n,s,l,i ^^ j,?_⟩
  have hm : m = scalar2 d * upper x * scale u 1 * lower y := pivot_eqP m hd
  calc
    g = switchP v i * m * switchP v j := by
      unfold m
      rw [← mul_assoc,← mul_assoc,switchP_self,one_mul,mul_assoc,switchP_self,mul_one]
    _ = scalar2 d * (switchP v i * upper x * scale u 1) * (lower y * switchP v j) := by
      rw [hm,← mul_assoc,← mul_assoc,← mul_assoc,scalar2,← Matrix.GeneralLinearGroup.scalar_commute]
      simp only [mul_assoc]
    _ = _ := by
      rw [hk,hl,← hs,← switchP_pair]
      simp only [mul_assoc]

theorem iwahori (g : G (localRing v)) :
    ∃ (r : (localRing v)ˣ) (n : ℤ) (k l : levelP v) (w : Bool),
      g = scalar2 r * k.val * scale (uniformizer v ^ n) 1 *
        (if w then weylP v else 1) * l.val := iwahoriP g

theorem cartan (hv : ¬bad v) (g : G (localRing v)) :
    ∃ (r : (localRing v)ˣ) (n : ℕ) (k l : levelP v),
      g = scalar2 r * k.val * scale (uniformizer v ^ n) 1 * l.val := by
  obtain ⟨r,n,k,l,w,rfl⟩ := iwahoriP g
  let W : levelP v := ⟨_,weyl_good hv⟩
  let S : levelP v := ⟨switchP v w,by cases w <;> simp [switchP,weyl_good hv]⟩
  cases n with
  | ofNat m =>
    refine ⟨r,m,k,S*l,?_⟩
    simp [S,mul_assoc]
  | negSucc m =>
    let t := uniformizer v ^ (m+1)
    have he : scale (uniformizer v ^ Int.negSucc m) 1 =
        scalar2 t⁻¹ * (weylP v * scale t 1 * weylP v) := by
      rw [weylP_scale,mul_assoc (scale 1 _),weylP_mul_self,mul_one,scalar2_scaleP,← scale_mulP]
      simp [t,zpow_negSucc]
    refine ⟨r*t⁻¹,m+1,k*W,W*S*l,?_⟩
    rw [he,← mul_assoc, mul_assoc (scalar2 r), scalar2,
      ← Matrix.GeneralLinearGroup.scalar_commute,map_mul]
    simp only [S,W,t,Subgroup.coe_mul,mul_assoc]

end
end Level23.Adelic.Uniform
