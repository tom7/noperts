module

public import Minimality.SplitRows

@[expose] public section

namespace Minimality.Split
open scoped RealInnerProductSpace

private theorem det_inner_expansion (a b w m d : ℝ³) :
    det3 a b w * ⟪d, m⟫ =
      det3 m b w * ⟪d, a⟫ + det3 a m w * ⟪d, b⟫ + det3 a b m * ⟪d, w⟫ := by
  simp only [det3, inner3]
  ring

private theorem inner_motion_neg_of_support {V : Finset ℝ³} {w ω τ x d : ℝ³}
    (hd : d ≠ 0) (hdw : ⟪d, w⟫ = 0)
    (hs : ∀ y ∈ V, ⟪d, y - x⟫ ≤ 0) (h : TiltCert V w ω τ x) :
    ⟪d, cross ω x + τ⟫ < 0 := by
  have hp : ∀ a b : ℝ³, 0 < det3 a b w → ⟪d, a⟫ ≤ 0 → ⟪d, b⟫ ≤ 0 →
      ⟪d, a⟫ < 0 ∨ ⟪d, b⟫ < 0 := by
    intro a b hab ha hb
    by_contra! hh
    have he := det_inner_expansion a b w d d
    rw [le_antisymm ha hh.1, le_antisymm hb hh.2, hdw] at he
    exact (mul_pos hab (real_inner_self_pos.mpr hd)).ne' (by simpa using he)
  rcases h with ⟨y₀, hy₀, y₁, hy₁, hab, hb, ha⟩ | ⟨a, ha, b, hb, c, hc, _, hab, hbc, hca⟩
  · let m := cross ω x + τ
    have ham : 0 < det3 m (y₀ - x) w := by
      convert ha using 1
      simp only [det3, PiLp.sub_apply]
      ring
    have hh := det_inner_expansion (y₁ - x) (y₀ - x) w m d
    rw [hdw, mul_zero, add_zero] at hh
    have hn : det3 (y₁ - x) (y₀ - x) w * ⟪d, m⟫ < 0 := by
      rw [hh]
      rcases hp _ _ hab (hs _ hy₁) (hs _ hy₀) with h₁ | h₀
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ham h₁)
          (mul_nonpos_of_nonneg_of_nonpos hb.le (hs _ hy₀))
      · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ham.le (hs _ hy₁))
          (mul_neg_of_pos_of_neg hb h₀)
    exact lt_of_not_ge (fun hm => hn.not_ge (mul_nonneg hab.le hm))
  · have h₁ : 0 < det3 (a - x) (b - x) w := by
      convert hab using 1
      simp only [det3, PiLp.sub_apply]
      ring
    have h₂ : 0 < det3 (c - x) (b - x) w * (-1) := by
      convert hbc using 1
      simp only [det3, PiLp.sub_apply]
      ring
    have h₃ : 0 < det3 (a - x) (c - x) w * (-1) := by
      convert hca using 1
      simp only [det3, PiLp.sub_apply]
      ring
    have n₂ : det3 (c - x) (b - x) w < 0 := by linarith
    have n₃ : det3 (a - x) (c - x) w < 0 := by linarith
    have hh := det_inner_expansion (a - x) (b - x) w (c - x) d
    rw [hdw, mul_zero, add_zero] at hh
    have hleft := mul_nonpos_of_nonneg_of_nonpos h₁.le (hs c hc)
    rcases hp _ _ h₁ (hs a ha) (hs b hb) with h | h
    · linarith [mul_pos_of_neg_of_neg n₂ h, mul_nonneg_of_nonpos_of_nonpos n₃.le (hs b hb)]
    · linarith [mul_nonneg_of_nonpos_of_nonpos n₂.le (hs a ha), mul_pos_of_neg_of_neg n₃ h]

/-- A chord in the projection plane that attains both supports along its own direction
precludes strict first-order insertion at that view. -/
theorem not_freeAt_of_supportChord {V : Finset ℝ³} {w p q : ℝ³}
    (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q) (ht : ⟪q - p, w⟫ = 0)
    (hmin : ∀ y ∈ V, 0 ≤ ⟪q - p, y - p⟫)
    (hmax : ∀ y ∈ V, ⟪q - p, y - q⟫ ≤ 0) : ¬ FreeAt V w := by
  rintro ⟨ω, τ, h⟩
  have hd : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  have hn := inner_motion_neg_of_support hd ht hmax (h q hq)
  have hm := inner_motion_neg_of_support (neg_ne_zero.mpr hd) (by rw [inner_neg_left, ht, neg_zero])
    (fun y hy => by rw [inner_neg_left]; exact neg_nonpos.mpr (hmin y hy)) (h p hp)
  rw [inner_neg_left] at hm
  have he : ⟪q - p, cross ω q + τ⟫ = ⟪q - p, cross ω p + τ⟫ := by
    simp only [inner3, cross_0, cross_1, cross_2, PiLp.sub_apply, PiLp.add_apply]
    ring
  linarith

end Minimality.Split
