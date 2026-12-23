module

public import Minimality.SeamGeCert
public import Minimality.SeamRouteFrame
public import Minimality.FaceTieBridge
public import Minimality.ResidueRows
public import Minimality.MidG0SeamS

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.FaceTieBridge Minimality.SeamGeCert Minimality.SeamRoute3 Minimality.MidG0SeamS
  Minimality.MidAssembly Minimality.T24.ResidueRows Minimality.Frame

namespace Minimality.SeamGeBase

/-! ### Pure algebra on the frame coordinates `x4 = (a,b,c)`, `x5 = (d,e,f)`, `x3 = (p,q,r)` -/

private theorem ac_gt {a b c d e f s t p q r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (hb : 0 < b) (hp0 : 0 < p) (hr0 : 0 < r) (b2 : 1 < a + b + c) (c6 : 1 < d + e + f)
    (hg : b * (p + r) - (a + c - 1) * (q - 1) = 0) : 1 < a + c := by
  by_contra h
  push Not at h
  have hpqr : 1 < p + q + r := by
    subst hp hq hr; linarith only [mul_pos hs (sub_pos.2 b2), mul_pos ht (sub_pos.2 c6), hs, b2, ht, c6]
  have h1 : 0 < (1 - a - c) * (1 - q) := by
    have : (1 - a - c) * (1 - q) = b * (p + r) := by linear_combination (-1) * hg
    rw [this]; exact mul_pos hb (add_pos hp0 hr0)
  have hu : 0 < 1 - a - c := by
    refine lt_of_le_of_ne (by linarith) fun h0 => ?_
    rw [← h0] at h1; simp at h1
  have hq1 : 0 < 1 - q := (mul_pos_iff_of_pos_left hu).1 h1
  have e : (1 - a - c) * (1 - q) = b * (p + r) := by linear_combination (-1) * hg
  linarith only [mul_pos (sub_pos.2 (by linarith : 1 - a - c < b)) hq1,
    mul_pos hb (sub_pos.2 hpqr), b2, hg, hq1, hb, hpqr]

private theorem q_gt {a b c d e f s t p q r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (hb : 0 < b) (hp0 : 0 < p) (hr0 : 0 < r) (b2 : 1 < a + b + c) (c6 : 1 < d + e + f)
    (hg : b * (p + r) - (a + c - 1) * (q - 1) = 0) : 1 < q := by
  have hac := ac_gt hs ht hp hq hr hb hp0 hr0 b2 c6 hg
  by_contra h
  push Not at h
  linarith only [mul_pos hb (add_pos hp0 hr0), mul_nonneg (sub_pos.2 hac).le (sub_nonneg.2 h), hg,
    hb, hp0, hr0, hac, h]

private theorem I1_id {a b c d e f s t p q r : ℝ} (hp : p = 1 + s * (a - 1) + t * (d - 1))
    (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (hg : b * (p + r) - (a + c - 1) * (q - 1) = 0) :
    (c * (q - 1) - b * r) * (e * (p + r) - (q - 1) * (d + f - 1)) =
      (q - 1) * (c * (d + e - 1) - f * (a + b - 1)) := by
  subst hp hq hr
  linear_combination (-f + b * f * s - c * e * s) * hg

private theorem I2_id {a b c d e f s t p q r : ℝ} (hp : p = 1 + s * (a - 1) + t * (d - 1))
    (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (hg : b * (p + r) - (a + c - 1) * (q - 1) = 0) :
    ((q - 1) - c * (q - 1) + b * r) * (p + q + r - 1) =
      (q - 1) * (a * (q - 1 + r) - p * (b + c - 1)) := by
  subst hp hq hr
  linear_combination (-1 + b * s + c * s + e * t + f * t) * hg

theorem pure_base {a b c d e f s t p q r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (hb : 0 < b) (hp0 : 0 < p) (hr0 : 0 < r) (b2 : 1 < a + b + c) (c6 : 1 < d + e + f)
    (hA6 : 0 < A6 a b c d e f) (c4 : 0 < c * (d + e - 1) - f * (a + b - 1))
    (d4 : 0 < a * (q - 1 + r) - p * (b + c - 1)) (d0 : 0 < p + q + r - 1)
    (hg : b * (p + r) - (a + c - 1) * (q - 1) = 0) :
    1 < q ∧ 0 < b / (q - 1) ∧ 0 < c - b / (q - 1) * r ∧ c - b / (q - 1) * r < 1 := by
  have hq1 := q_gt hs ht hp hq hr hb hp0 hr0 b2 c6 hg
  have hK : 0 < q - 1 := sub_pos.2 hq1
  have hKA : (q - 1) * (c - b / (q - 1) * r) = c * (q - 1) - b * r := by
    field_simp
  have hDv : 0 < e * (p + r) - (q - 1) * (d + f - 1) := by
    rw [Dv_eq hp hq hr]; linarith only [mul_pos hs hA6, c6, hs, hA6]
  refine ⟨hq1, div_pos hb hK, ?_, ?_⟩
  · have h1 := I1_id hp hq hr hg
    have : (c - b / (q - 1) * r) * (e * (p + r) - (q - 1) * (d + f - 1)) =
        c * (d + e - 1) - f * (a + b - 1) := by
      refine mul_left_cancel₀ hK.ne' ?_
      rw [← mul_assoc, hKA, h1]
    exact (mul_pos_iff_of_pos_right hDv).1 (this ▸ c4)
  · have h2 := I2_id hp hq hr hg
    have : (1 - (c - b / (q - 1) * r)) * (p + q + r - 1) =
        a * (q - 1 + r) - p * (b + c - 1) := by
      refine mul_left_cancel₀ hK.ne' ?_
      have : (q - 1) * (1 - (c - b / (q - 1) * r)) = (q - 1) - c * (q - 1) + b * r := by
        field_simp; ring
      rw [← mul_assoc, this, h2]
    have := (mul_pos_iff_of_pos_right d0).1 (this ▸ d4)
    linarith

/-! ### Frame layer -/

theorem facts_expand {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    1 < Y 4 0 + Y 4 1 + Y 4 2 ∧ 1 < Y 5 0 + Y 5 1 + Y 5 2 ∧
    0 < Y 4 2 * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 4 0 + Y 4 1 - 1) ∧
    0 < Y 4 0 * (Y 3 1 - 1 + Y 3 2) - Y 3 0 * (Y 4 1 + Y 4 2 - 1) ∧
    0 < Y 3 0 + Y 3 1 + Y 3 2 - 1 := by
  have b2 := H.b2
  have c6 := H.c6
  have c4 := H.c4
  have d4 := H.d4
  have d0 := H.d0
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6] at b2 c6 c4 d4 d0
  simp at b2 c6 c4 d4 d0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [b2, c6, c4, d4, d0]

private theorem decomp_explicit {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hb : 1 < b3 x) (hg : gdet x = 0) :
    x 4 - x 0 = (frameY x 1 0 2 6 4 2 - (frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 3 1 - 1)) *
        frameY x 1 0 2 6 3 2) • (x 6 - x 0) +
      (frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 3 1 - 1)) • (x 3 - x 2) := by
  have hE := frameE_det_ne F
  have D := frame_decomp209 hE
  have hb' : 1 < frameY x 1 0 2 6 3 1 := hb
  have hg' := hg
  simp only [gdet, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hg'
  rw [T24.TailCerts.frameY_0 hE, T24.TailCerts.frameY_2 hE, T24.TailCerts.frameY_6 hE] at hg'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg'
  set β := frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 3 1 - 1) with hβ
  have hβ2 : frameY x 1 0 2 6 4 1 = β * (frameY x 1 0 2 6 3 1 - 1) := by
    rw [hβ]; field_simp
  have key : frameY x 1 0 2 6 4 0 - 1 + frameY x 1 0 2 6 4 2
      = β * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 2) := by
    have h0 : (frameY x 1 0 2 6 3 1 - 1) * ((frameY x 1 0 2 6 4 0 - 1 + frameY x 1 0 2 6 4 2)
        - β * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 2)) = 0 := by
      rw [hβ2] at hg'; linear_combination -hg'
    have := (mul_eq_zero.1 h0).resolve_left (by linarith)
    linarith
  have s : ∀ i j : Fin 7, x i - x j = (x i - x 1) - (x j - x 1) := fun i j => by abel
  rw [s 4 0, s 6 0, s 3 2, D 4, D 0, D 6, D 3, D 2, T24.TailCerts.frameY_0 hE,
    T24.TailCerts.frameY_2 hE, T24.TailCerts.frameY_6 hE]
  match_scalars <;> simp <;> linarith only [key, hβ2]

/-- **Item 1 + the B, A part of item 2.**  On the seam `g = 0` the frame coordinates exist and
`0 < B`, `0 < A < 1`; no `c >= r`, no metric. -/
theorem seam_base0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0) :
    ∃ B A : ℝ, Coord x B A s t ∧ 0 < B ∧ 0 < A ∧ A < 1 := by
  have H := facts_of_fac F hs ht hx3
  obtain ⟨c1, c2, c3⟩ := coords3 F hs ht hx3
  have hgq := gdet_eq F hs ht hx3
  obtain ⟨hA6, -⟩ := facts_poly H
  obtain ⟨b2, c6, c4, d4, d0⟩ := facts_expand H
  have hg' : frameY x 1 0 2 6 4 1 * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 2)
      - (frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1) * (frameY x 1 0 2 6 3 1 - 1) = 0 := by
    rw [← hgq]; exact hg
  obtain ⟨hq1, hB, hA0, hA1⟩ := pure_base hs ht c1 c2 c3 H.p41 H.p30 H.p32 b2 c6 hA6 c4 d4 d0 hg'
  refine ⟨_, _, ⟨?_, hx3⟩, hB, hA0, hA1⟩
  rw [decomp_explicit F hq1 hg]
  module

section metric
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

private theorem ip_ha5 (C : Coord x B A s t) : ⟪x 5 - x 0, x 5 - x 2⟫ =
    -((t - 1) * gm x 2 2 + (B * s - 1) * gm x 0 2 - A * s * gm x 1 2) := by
  rw [C.ip 5 0 5 2 (by decide) (by decide) (by decide) (by decide)]; gev

private theorem ip_ha56 (C : Coord x B A s t) : ⟪x 5 - x 0, x 6 - x 0⟫ = -gm x 1 2 := by
  rw [C.ip 5 0 6 0 (by decide) (by decide) (by decide) (by decide)]; gev

/-- **Item 2, `t >= 1`**: `(t-1) H33 = ha5 + A s ha56 - (B s - 1) h5` (`h5 = 0`). -/
theorem seam_t_ge_one (C : Coord x B A s t) (hA0 : 0 < A) (hs0 : 0 < s) (h05 : x 0 ≠ x 5)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫) (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0) : 1 ≤ t := by
  have g13 := r_h5 C h5
  have g33 := sq05 C h05
  have e5 := ip_ha5 C
  have e56 := ip_ha56 C
  rw [g13] at e5
  by_contra h
  push Not at h
  linarith only [mul_pos (sub_pos.2 h) g33,
    mul_nonneg (mul_pos hA0 hs0).le (by linarith : 0 ≤ gm x 1 2), ha56, e56, ha5, e5, h, g33,
    hA0, hs0]

end metric

section factsA
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

end factsA

/-! ### Item 4: wrappers with Coord/Base replaced by the seam hypotheses -/

end Minimality.SeamGeBase

