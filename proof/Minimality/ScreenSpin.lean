module

public import Minimality.SplitRows

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace Minimality.Split

private theorem support_det_identity (a b w n v : ℝ³) :
    det3 a b w * ⟪n,v⟫ =
      det3 v b w * ⟪n,a⟫ + det3 a v w * ⟪n,b⟫ + det3 a b v * ⟪n,w⟫ := by
  simp only [det3, inner3]
  ring

private theorem support_det_strict {a b w n : ℝ³} (hD : 0 < det3 a b w)
    (hn : n ≠ 0) (hperp : ⟪n,w⟫ = 0)
    (ha : ⟪n,a⟫ ≤ 0) (hb : ⟪n,b⟫ ≤ 0) :
    ⟪n,a⟫ < 0 ∨ ⟪n,b⟫ < 0 := by
  by_contra! h
  have he := support_det_identity a b w n n
  rw [le_antisymm ha h.1,le_antisymm hb h.2,hperp] at he
  exact (mul_pos hD (real_inner_self_pos.mpr hn)).ne' (by simpa only [mul_zero,add_zero] using he)

/-- The first-order motion at a support point moves it strictly away
from the supporting line in any nonzero screen direction. -/
theorem TiltCert.support_velocity_neg {V : Finset ℝ³} {w ω τ x n : ℝ³}
    (h : TiltCert V w ω τ x) (hn : n ≠ 0) (hperp : ⟪n,w⟫ = 0)
    (hmax : ∀ y ∈ V, ⟪n,y⟫ ≤ ⟪n,x⟫) :
    ⟪n,cross ω x+τ⟫ < 0 := by
  have hle (y : ℝ³) (hy : y ∈ V) : ⟪n,y-x⟫ ≤ 0 := by
    rw [inner_sub_right]
    exact sub_nonpos.mpr (hmax y hy)
  rcases h with ⟨p,hp,q,hq,hD,hqv,hpv⟩ | ⟨a,ha,b,hb,c,hc,hD,h1,h2,h3⟩
  · let v := cross ω x+τ
    have hpv' : 0 < det3 v (p-x) w := by
      convert hpv using 1
      simp only [v,det3,PiLp.add_apply,PiLp.sub_apply]
      ring
    have he := support_det_identity (q-x) (p-x) w n v
    rw [hperp,mul_zero,add_zero] at he
    have hneg : det3 (q-x) (p-x) w * ⟪n,v⟫ < 0 := by
      rw [he]
      rcases support_det_strict hD hn hperp (hle q hq) (hle p hp) with hq' | hp'
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hpv' hq')
          (mul_nonpos_of_nonneg_of_nonpos hqv.le (hle p hp))
      · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hpv'.le (hle q hq))
          (mul_neg_of_pos_of_neg hqv hp')
    exact neg_of_mul_neg_right hneg hD.le
  · exfalso
    let A := b-a
    let B := c-a
    let v := x-a
    let D := det3 A B w
    let p := det3 v B w
    let q := det3 A v w
    have hp : 0 < p := by
      convert h3 using 1
      simp only [p,v,B,det3,PiLp.sub_apply]
      ring
    have hq : 0 < q := h1
    have hr : 0 < D-p-q := by
      convert h2 using 1
      simp only [D,p,q,A,B,v,det3,PiLp.sub_apply]
      ring
    have he := support_det_identity A B w n v
    simp only [hperp,mul_zero,add_zero,A,B,v,inner_sub_right] at he
    change D*(⟪n,x⟫-⟪n,a⟫) = p*(⟪n,b⟫-⟪n,a⟫)+q*(⟪n,c⟫-⟪n,a⟫) at he
    have hsum : (D-p-q)*(⟪n,a⟫-⟪n,x⟫)+p*(⟪n,b⟫-⟪n,x⟫)+
        q*(⟪n,c⟫-⟪n,x⟫) = 0 := by linarith only [he]
    have hna := hmax a ha
    have hnb := hmax b hb
    have hnc := hmax c hc
    have hza : ⟪n,a⟫ = ⟪n,x⟫ := by
      apply le_antisymm hna
      by_contra! hlt
      linarith only [hsum,mul_neg_of_pos_of_neg hr (sub_neg.mpr hlt),
        mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hnb),
        mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr hnc)]
    have hzb : ⟪n,b⟫ = ⟪n,x⟫ := by
      apply le_antisymm hnb
      by_contra! hlt
      rw [hza,sub_self,mul_zero,zero_add] at hsum
      linarith only [hsum,mul_neg_of_pos_of_neg hp (sub_neg.mpr hlt),
        mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr hnc)]
    have hzc : ⟪n,c⟫ = ⟪n,x⟫ := by
      apply le_antisymm hnc
      by_contra! hlt
      rw [hza,hzb,sub_self,mul_zero,zero_add] at hsum
      linarith only [hsum,mul_neg_of_pos_of_neg hq (sub_neg.mpr hlt)]
    have hA : ⟪n,A⟫ = 0 := by simp only [A,inner_sub_right,hza,hzb,sub_self]
    have hB : ⟪n,B⟫ = 0 := by simp only [B,inner_sub_right,hza,hzc,sub_self]
    rcases support_det_strict hD hn hperp hA.le hB.le with hneg | hneg
    · exact hneg.ne hA
    · exact hneg.ne hB

/-- A strict motion cannot have constant velocity in a nonzero screen
direction, since its two opposite supports must both move inward. -/
private theorem no_constant_screen_velocity {V : Finset ℝ³} (hne : V.Nonempty)
    {w ω τ n : ℝ³} (hn : n ≠ 0) (hperp : ⟪n,w⟫ = 0)
    (h : ∀ n ≠ 0, ⟪n,w⟫ = 0 → ∀ x ∈ V,
      (∀ y ∈ V, ⟪n,y⟫ ≤ ⟪n,x⟫) → ⟪n,cross ω x+τ⟫ < 0)
    (hconst : ∀ x ∈ V, ⟪n,cross ω x⟫ = 0) : False := by
  obtain ⟨a,ha,hm⟩ := exists_max_image V (fun x => ⟪n,x⟫) hne
  obtain ⟨b,hb,hp⟩ := exists_max_image V (fun x => ⟪-n,x⟫) hne
  have h1 := h n hn hperp a ha hm
  have h2 := h (-n) (neg_ne_zero.mpr hn)
    (by rw [inner_neg_left,hperp,neg_zero]) b hb hp
  simp only [inner_add_right,hconst a ha,zero_add] at h1
  simp only [inner_neg_left,inner_add_right,hconst b hb] at h2
  linarith only [h1,h2]

private theorem spin_ne_zero_of_support {V : Finset ℝ³} (hne : V.Nonempty)
    {w ω τ : ℝ³} (hd : ∃ a b, 0 < det3 a b w)
    (h : ∀ n ≠ 0, ⟪n,w⟫ = 0 → ∀ x ∈ V,
      (∀ y ∈ V, ⟪n,y⟫ ≤ ⟪n,x⟫) → ⟪n,cross ω x+τ⟫ < 0) :
    ⟪ω,w⟫ ≠ 0 := by
  intro hw
  by_cases hω : ω = 0
  · obtain ⟨a,b,hD⟩ := hd
    let n := cross w a
    have he : ⟪n,b⟫ = det3 a b w := by
      simp only [n,inner3,det3,cross_0,cross_1,cross_2]
      ring
    have hn : n ≠ 0 := by
      intro hz
      rw [hz,inner_zero_left] at he
      exact hD.ne' he.symm
    exact no_constant_screen_velocity hne hn (inner_cross_left w a) h (by
      intro y _
      simp [hω,inner3])
  · exact no_constant_screen_velocity hne hω hw h (by
      intro y _
      rw [real_inner_comm]
      exact inner_cross_left ω y)

private theorem exists_pos_det_of_tiltCert {V : Finset ℝ³} {w ω τ x : ℝ³}
    (h : TiltCert V w ω τ x) : ∃ a b, 0 < det3 a b w := by
  rcases h with ⟨p,_,q,_,hd,_⟩ | ⟨p,_,q,_,r,_,hd,_⟩
  · exact ⟨q-x,p-x,hd⟩
  · exact ⟨q-p,r-p,hd⟩

/-- Strict first-order freedom requires a nonzero spin about the view.
Translation and rotation about a screen axis alone cannot suffice. -/
theorem spin_ne_zero_of_tiltCert {V : Finset ℝ³} (hne : V.Nonempty)
    {w ω τ : ℝ³} (h : ∀ x ∈ V, TiltCert V w ω τ x) :
    ⟪ω,w⟫ ≠ 0 := by
  obtain ⟨x,hx⟩ := hne
  exact spin_ne_zero_of_support ⟨x,hx⟩ (exists_pos_det_of_tiltCert (h x hx))
    (fun n hn hw y hy hm => (h y hy).support_velocity_neg hn hw hm)

/-- A view cannot have strict motions of opposite spin signs.
Adding their normalized velocities would move both opposite supports
inward while having zero spin. -/
theorem unitSpinOpposite_impossible {V : Finset ℝ³} (hne : V.Nonempty)
    {w ω₁ ω₂ τ₁ τ₂ : ℝ³} (hp : ⟪ω₁,w⟫ = 1) (hn : ⟪ω₂,w⟫ = -1)
    (h₁ : ∀ x ∈ V, TiltCert V w ω₁ τ₁ x) (h₂ : ∀ x ∈ V, TiltCert V w ω₂ τ₂ x) :
    False := by
  obtain ⟨x,hx⟩ := hne
  have hh : ⟪ω₁+ω₂,w⟫ = 0 := by rw [inner_add_left,hp,hn]; norm_num
  refine (spin_ne_zero_of_support (ω := ω₁+ω₂) (τ := τ₁+τ₂)
    ⟨x,hx⟩ (exists_pos_det_of_tiltCert (h₁ x hx)) ?_) hh
  intro n hn hw y hy hm
  have h₁' := (h₁ y hy).support_velocity_neg hn hw hm
  have h₂' := (h₂ y hy).support_velocity_neg hn hw hm
  have he : ⟪n,cross (ω₁+ω₂) y+(τ₁+τ₂)⟫ =
      ⟪n,cross ω₁ y+τ₁⟫+⟪n,cross ω₂ y+τ₂⟫ := by
    simp only [inner3,PiLp.add_apply,cross_0,cross_1,cross_2]
    ring
  rw [he]
  exact add_neg h₁' h₂'

/-- Fix the magnitude of the spin and remove the invisible
translation component along the view. At fixed view this leaves two
choices of spin sign, each with four real motion coordinates. -/
theorem freeAt_iff_unitSpin {V : Finset ℝ³} (hne : V.Nonempty) (w : ℝ³) :
    FreeAt V w ↔ ∃ ω τ : ℝ³, |⟪ω,w⟫| = 1 ∧ ⟪τ,w⟫ = 0 ∧
      ∀ x ∈ V, TiltCert V w ω τ x := by
  constructor
  · rintro ⟨ω,τ,h⟩
    have hn := spin_ne_zero_of_tiltCert hne h
    have hw : w ≠ 0 := by
      intro hz
      exact hn (by simp [hz])
    have hwpos := real_inner_self_pos.mpr hw
    let l := |⟪ω,w⟫|⁻¹
    let k := ⟪τ,w⟫/⟪w,w⟫
    have hl : 0 < l := inv_pos.mpr (abs_pos.mpr hn)
    have hk : k*⟪w,w⟫ = ⟪τ,w⟫ := div_mul_cancel₀ _ hwpos.ne'
    let τ' := l • τ-(l*k) • w
    have he (a y : ℝ³) : det3 a (cross (l • ω) y+τ') w =
        l*det3 a (cross ω y+τ) w := by
      simp only [τ',det3,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,
        smul_eq_mul,cross_0,cross_1,cross_2]
      ring
    refine ⟨l • ω,τ',?_,?_,?_⟩
    · rw [real_inner_smul_left,abs_mul,abs_of_pos hl]
      exact inv_mul_cancel₀ (abs_pos.mpr hn).ne'
    · simp only [τ',inner_sub_left,real_inner_smul_left]
      rw [mul_assoc,hk,sub_self]
    · intro x hx
      rcases h x hx with ⟨a,ha,b,hb,h0,h1,h2⟩ | hhidden
      · exact Or.inl ⟨a,ha,b,hb,h0,by rw [he]; exact mul_pos hl h1,
          by rw [he]; exact mul_pos hl h2⟩
      · exact Or.inr hhidden
  · rintro ⟨ω,τ,_,_,h⟩
    exact ⟨ω,τ,h⟩

end Minimality.Split
