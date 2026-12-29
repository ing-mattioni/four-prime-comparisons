module
public import Level23.AtTwo

/-!
Removing the factors at 2 and 3 from X - 3sY, with s = 1 + 2ω.
All pairs are in the integral basis (1,ω), where ω² + ω + 1 = 0.
-/
@[expose] public section
namespace Level23.Eisenstein
open Normalize

def norm (a b : ℤ) := a^2-a*b+b^2

/-- (l,-3t) equals δ, s²δ or s³δ respectively, with δ = a+bω. -/
def Strip (l t a b : ℤ) : Prop :=
  (l = a ∧ -3*t = b) ∨ (l = -3*a ∧ t = b) ∨
    (l = -3*(a-2*b) ∧ t = 2*a-b)

theorem strip_exists (l t : ℤ) (ht : ¬ (3:ℤ) ∣ t) :
    ∃ a b, Strip l t a b ∧ ¬ (3:ℤ) ∣ a+b ∧ ((3:ℤ) ∣ b ∨ (3:ℤ) ∣ l) := by
  by_cases h : (3:ℤ) ∣ l
  · obtain ⟨r,rfl⟩ := h
    by_cases hr : (3:ℤ) ∣ r-t
    · obtain ⟨z,hz⟩ := hr
      exact ⟨t+z,t+2*z,Or.inr (Or.inr ⟨by omega,by omega⟩),by omega,Or.inr (by omega)⟩
    · exact ⟨-r,t,Or.inr (Or.inl ⟨by omega,rfl⟩),by omega,Or.inr (by omega)⟩
  · exact ⟨l,-3*t,Or.inl ⟨rfl,rfl⟩,by omega,Or.inl (by omega)⟩

theorem Strip.norm_dvd {l t a b : ℤ} (h : Strip l t a b) :
    norm a b ∣ norm l (-3*t) := by
  rcases h with ⟨rfl,h⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [h]
  · exact ⟨9,by unfold norm; ring⟩
  · exact ⟨27,by unfold norm; ring⟩

theorem Strip.two {l t a b : ℤ} (h : Strip l t a b) :
    (2:ℤ) ∣ b ↔ (2:ℤ) ∣ -3*t := by unfold Strip at h; omega

/-- δ = ω^u γ. Here γ = c+dω. -/
def Rotate (a b c d u : ℤ) : Prop :=
  (u = 0 ∧ a = c ∧ b = d) ∨ (u = 1 ∧ a = -d ∧ b = c-d) ∨
    (u = 2 ∧ a = d-c ∧ b = -c)

theorem rotate_exists (a b : ℤ) (h : ¬ (3:ℤ) ∣ a+b) :
    ∃ c d u, Rotate a b c d u ∧ (3:ℤ) ∣ d ∧ ¬ (3:ℤ) ∣ c ∧ ((3:ℤ) ∣ b → u = 0) := by
  by_cases hb : (3:ℤ) ∣ b
  · exact ⟨a,b,0,Or.inl ⟨rfl,rfl,rfl⟩,hb,by omega,fun _ ↦ rfl⟩
  by_cases ha : (3:ℤ) ∣ a
  · exact ⟨b-a,-a,1,Or.inr (Or.inl ⟨rfl,by omega,by omega⟩),by omega,by omega,by omega⟩
  have he : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hf : b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hd : (3:ℤ) ∣ a-b := by rcases he with he|he <;> rcases hf with hf|hf <;> omega
  · exact ⟨-b,a-b,2,Or.inr (Or.inr ⟨rfl,by omega,by omega⟩),hd,by omega,by omega⟩

theorem Rotate.norm_eq {a b c d u : ℤ} (h : Rotate a b c d u) :
    norm a b = norm c d := by
  rcases h with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> unfold norm <;> ring

/-- Exact division by the 2-part, retaining the primary correction at 3. -/
structure Data (k X Y f l t a b c d u : ℤ) : Prop where
  scale : f = if k = 1 then 1 else 2
  first : f*l = X-3*Y
  second : f*t = 2*Y
  odd : ¬ (2:ℤ) ∣ norm l (-3*t)
  strip : Strip l t a b
  rotate : Rotate a b c d u
  primary : (3:ℤ) ∣ d
  unit : ¬ (3:ℤ) ∣ c
  correction : u = 0 ∨ (3:ℤ) ∣ X

theorem data_exists {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p)
    {k m X Y : ℤ} (hg : Good p k m X Y) :
    ∃ f l t a b c d u, Data k X Y f l t a b c d u := by
  obtain ⟨he,hk,hm,hy⟩ := hg
  have hh : ∃ f l t : ℤ, f = (if k = 1 then 1 else 2) ∧ f*l = X-3*Y ∧
      f*t = 2*Y ∧ ¬ (2:ℤ) ∣ norm l (-3*t) := by
    rcases hk with rfl|⟨rfl,⟨x,hx⟩,⟨y,hy'⟩⟩
    · refine ⟨1,X-3*Y,2*Y,by decide,one_mul _,one_mul _,?_⟩
      rw [show norm (X-3*Y) (-3*(2*Y)) = X^2+23*Y^2 + 4*Y^2 by unfold norm; ring,he]
      have hp2 := hp.out.odd_of_ne_two (by omega)
      obtain ⟨w,hw⟩ : Odd (p:ℤ) := by exact_mod_cast hp2
      rcases hm with rfl|⟨rfl,_⟩ <;> norm_num <;> omega
    · refine ⟨2,(X-3*Y)/2,Y,by decide,by omega,rfl,?_⟩
      intro hd
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
      have hy1 : (Y:ZMod 2) = 1 := by rw [hy']; push_cast; rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
      unfold norm at h
      push_cast at h
      rw [hy1] at h
      exact (by decide : ∀ z : ZMod 2, z^2-z*(-3*1)+(-3*1)^2 ≠ 0) _ h
  obtain ⟨f,l,t,hf,hl,ht,ho⟩ := hh
  have h3 : ¬ (3:ℤ) ∣ t := by split at hf <;> subst f <;> omega
  obtain ⟨a,b,hs,hn,hb⟩ := strip_exists l t h3
  obtain ⟨c,d,u,hr,hd,hc,hu⟩ := rotate_exists a b hn
  refine ⟨f,l,t,a,b,c,d,u,hf,hl,ht,ho,hs,hr,hd,hc,?_⟩
  rcases hb with h|h
  · exact Or.inl (hu h)
  · right; split at hf <;> subst f <;> omega

end Level23.Eisenstein
