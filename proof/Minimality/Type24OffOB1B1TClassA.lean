module

public import Minimality.M4Type24
public import Minimality.Type24OB1T1

/-!
# Type 24 off-`OB1`, B1T: class A of the `S3` corner is outside the open region (job B1T-CLASSA-LEAN)

nopert229 notes/B1TX2-SPEC.md, sections 13-14.  On `S3` (`f3 x2 = f3 x6`) with the tie `<x2 - x6, x5 - x0> = 0`,
`0 < <x4 - x0, x5 - x0>` and `f3 x1 < f3 x6` (class A):

* `b1tx2_side026`: `x 1` and `x 4` lie strictly on opposite sides of the plane `0 2 6` (facets `012`, `016`, `046`);
* `b1tx2_W_ne`: `x4 - x0` and `x5 - x0` are not parallel (facet `025`);
* `classA_core`: the pure algebra (`vol3` identities `I1`, `J` of the spec);
* `b1tx2_s3_classA_not_open`: `oblX0 x 4 < 1` and `oblX0 x 5 < 1`, so class A contradicts `1 ≤ oblX0 x 4`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.T24.OSpec


private theorem ca_inner (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

private theorem ca_crs0 (a b : ℝ³) : (crs3 a b) 0 = a 1 * b 2 - a 2 * b 1 := by simp [crs3]
private theorem ca_crs1 (a b : ℝ³) : (crs3 a b) 1 = a 2 * b 0 - a 0 * b 2 := by simp [crs3]
private theorem ca_crs2 (a b : ℝ³) : (crs3 a b) 2 = a 0 * b 1 - a 1 * b 0 := by simp [crs3]

/-- `vol3 e4 e5 (crs3 e4 e5) = |W|^2` -/
private theorem ca_vol_W (u v : ℝ³) : vol3 u v (crs3 u v) = ⟪crs3 u v, crs3 u v⟫ := by
  simp only [ca_inner, vol3, ca_crs0, ca_crs1, ca_crs2]; ring

private theorem ca_vol_inner (u v w : ℝ³) : vol3 u v w = ⟪crs3 u v, w⟫ := by
  simp only [ca_inner, vol3, ca_crs0, ca_crs1, ca_crs2]; ring

/-- three vectors orthogonal to a nonzero `N` are coplanar -/
private theorem ca_coplanar (a b c N : ℝ³) (hN : N ≠ 0) (ha : ⟪N, a⟫ = 0) (hb : ⟪N, b⟫ = 0)
    (hc : ⟪N, c⟫ = 0) : vol3 a b c = 0 := by
  have hNN : 0 < ⟪N, N⟫ := real_inner_self_pos.mpr hN
  have : vol3 a b c * ⟪N, N⟫ = 0 := by
    simp only [ca_inner, vol3] at ha hb hc ⊢
    linear_combination (N 0 * (b 1 * c 2 - b 2 * c 1) + N 1 * (b 2 * c 0 - b 0 * c 2) + N 2 * (b 0 * c 1 - b 1 * c 0)) * ha
      + (N 0 * (c 1 * a 2 - c 2 * a 1) + N 1 * (c 2 * a 0 - c 0 * a 2) + N 2 * (c 0 * a 1 - c 1 * a 0)) * hb
      + (N 0 * (a 1 * b 2 - a 2 * b 1) + N 1 * (a 2 * b 0 - a 0 * b 2) + N 2 * (a 0 * b 1 - a 1 * b 0)) * hc
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · linarith

/-- `N` orthogonal to `e4, e5`: `|W|^2 <N,v> = <N,W> <W,v>`. -/
private theorem ca_parallel (e4 e5 N v : ℝ³) (h4 : ⟪N, e4⟫ = 0) (h5 : ⟪N, e5⟫ = 0) :
    ⟪crs3 e4 e5, crs3 e4 e5⟫ * ⟪N, v⟫ = ⟪N, crs3 e4 e5⟫ * ⟪crs3 e4 e5, v⟫ := by
  simp only [ca_inner, ca_crs0, ca_crs1, ca_crs2] at h4 h5 ⊢
  set w0 := e4 1 * e5 2 - e4 2 * e5 1 with hw0
  set w1 := e4 2 * e5 0 - e4 0 * e5 2 with hw1
  set w2 := e4 0 * e5 1 - e4 1 * e5 0 with hw2
  linear_combination (v 0 * (w1 * e4 2 - w2 * e4 1) + v 1 * (w2 * e4 0 - w0 * e4 2) + v 2 * (w0 * e4 1 - w1 * e4 0)) * h5
    - (v 0 * (w1 * e5 2 - w2 * e5 1) + v 1 * (w2 * e5 0 - w0 * e5 2) + v 2 * (w0 * e5 1 - w1 * e5 0)) * h4

theorem classA_core (e4 e5 d b p N : ℝ³) (hW : crs3 e4 e5 ≠ 0)
    (hN4 : ⟪N, e4⟫ = 0) (hN5 : ⟪N, e5⟫ = 0) (hNd : ⟪N, d⟫ = 0)
    (hNb : 0 < ⟪N, b⟫) (hNp : ⟪N, p⟫ < 0) (hc : 0 < ⟪e4, e5⟫) (htie : ⟪d, e5⟫ = 0) (hd : d ≠ 0) :
    vol3 e4 b d * ⟪e5, e5⟫ = ⟪e4, e5⟫ * vol3 e5 b d ∧ vol3 e5 b d * vol3 p d e4 < 0 := by
  have hN0 : N ≠ 0 := by
    intro h; rw [h] at hNb; simp at hNb
  have hcop : vol3 e4 e5 d = 0 := ca_coplanar e4 e5 d N hN0 hN4 hN5 hNd
  have hW2 : 0 < ⟪crs3 e4 e5, crs3 e4 e5⟫ := real_inner_self_pos.mpr hW
  have hV : vol3 (e4 - 0) (e5 - 0) (crs3 e4 e5 - 0) ≠ 0 := by
    simp only [sub_zero]; rw [ca_vol_W]; exact hW2.ne'
  have hcr := cramer_vec 0 e4 e5 (crs3 e4 e5) d hV
  simp only [sub_zero, zero_add, hcop, zero_div, zero_smul, add_zero] at hcr
  obtain ⟨α, β, hdc⟩ : ∃ α β : ℝ, ∀ i, d i = α * e4 i + β * e5 i := by
    refine ⟨vol3 d e5 (crs3 e4 e5) / vol3 e4 e5 (crs3 e4 e5),
      vol3 e4 d (crs3 e4 e5) / vol3 e4 e5 (crs3 e4 e5), fun i => ?_⟩
    have := congrArg (fun v : ℝ³ => v i) hcr
    simpa using this
  have hn5 : 0 < ⟪e5, e5⟫ := by
    apply real_inner_self_pos.mpr
    intro h; rw [h] at hc; simp at hc
  have htie' : α * ⟪e4, e5⟫ + β * ⟪e5, e5⟫ = 0 := by
    simp only [ca_inner, hdc] at htie ⊢
    linear_combination htie
  have hα : α ≠ 0 := by
    intro h0
    rw [h0] at htie'
    have hβ : β = 0 := by
      have : β * ⟪e5, e5⟫ = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · linarith
    apply hd
    ext i
    simp [hdc, h0, hβ]
  have e1 : vol3 e5 b d = α * vol3 e4 e5 b := by
    simp only [vol3, hdc]; ring
  have e2 : vol3 p d e4 = -(β * vol3 e4 e5 p) := by
    simp only [vol3, hdc]; ring
  have e3 : vol3 e4 b d * ⟪e5, e5⟫ - ⟪e4, e5⟫ * vol3 e5 b d = vol3 e4 b e5 * (α * ⟪e4, e5⟫ + β * ⟪e5, e5⟫) := by
    simp only [vol3, ca_inner, hdc]; ring
  refine ⟨by rw [htie'] at e3; linarith, ?_⟩
  -- sign
  have pb := ca_parallel e4 e5 N b hN4 hN5
  have pp := ca_parallel e4 e5 N p hN4 hN5
  rw [show ⟪crs3 e4 e5, b⟫ = vol3 e4 e5 b from (ca_vol_inner _ _ _).symm] at pb
  rw [show ⟪crs3 e4 e5, p⟫ = vol3 e4 e5 p from (ca_vol_inner _ _ _).symm] at pp
  set n := ⟪N, crs3 e4 e5⟫ with hn
  set w2 := ⟪crs3 e4 e5, crs3 e4 e5⟫ with hw2
  set Vb := vol3 e4 e5 b
  set Vp := vol3 e4 e5 p
  have hnne : n ≠ 0 := by
    intro h0; rw [h0, zero_mul] at pb
    have : w2 * ⟪N, b⟫ > 0 := mul_pos hW2 hNb
    linarith
  have hVV : Vb * Vp < 0 := by
    have hn2 : 0 < n ^ 2 := by positivity
    have : n ^ 2 * (Vb * Vp) = w2 ^ 2 * (⟪N, b⟫ * ⟪N, p⟫) := by
      have := congrArg₂ (· * ·) pb pp
      linarith only [this]
    have hneg : w2 ^ 2 * (⟪N, b⟫ * ⟪N, p⟫) < 0 := by
      have : ⟪N, b⟫ * ⟪N, p⟫ < 0 := mul_neg_of_pos_of_neg hNb hNp
      have : 0 < w2 ^ 2 := by positivity
      nlinarith
    by_contra hh
    push Not at hh
    linarith only [mul_nonneg hn2.le hh, this, hneg, hn2, hh]
  have key : vol3 e5 b d * vol3 p d e4 * ⟪e5, e5⟫ = α ^ 2 * ⟪e4, e5⟫ * (Vb * Vp) := by
    rw [e1, e2]
    have : β * ⟪e5, e5⟫ = -(α * ⟪e4, e5⟫) := by linarith
    linear_combination (-(α * Vb * Vp)) * this
  have hpos : 0 < α ^ 2 * ⟪e4, e5⟫ := by positivity
  have : vol3 e5 b d * vol3 p d e4 * ⟪e5, e5⟫ < 0 := by
    rw [key]; exact mul_neg_of_pos_of_neg hpos hVV
  by_contra hh
  push Not at hh
  linarith only [mul_nonneg hh hn5.le, this, hh, hn5]


/-- `side026`: `x 1` and `x 4` lie strictly on opposite sides of the plane `0 2 6`
(`h(y) = vol3 (x 2 - x 0) (x 6 - x 0) (y - x 0)`), from facets `012`, `016`, `046` only. -/
theorem b1tx2_side026 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    vol3 (x 2 - x 0) (x 6 - x 0) (x 1 - x 0) * vol3 (x 2 - x 0) (x 6 - x 0) (x 4 - x 0) < 0 := by
  have T := type24OfFac F
  have hD : det24 x ≠ 0 := T.det_ne
  have q4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hev := fac_eval F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at hev
  have f1 := F.neg 4 1 (by decide)
  have f2 := F.neg 4 2 (by decide)
  have hS : 0 < oblX0 x 4 + oblX2 x 4 - 1 + oblX6 x 4 := by
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg_of_nonpos_of_nonpos f1.le hh, mul_pos_of_neg_of_neg f2 (neg_neg_of_pos q4)]
  have e0 : oblX0 x 4 * det24 x = vol3 (x 4 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    unfold oblX0; field_simp
  have e2 : oblX2 x 4 * det24 x = vol3 (x 0 - x 1) (x 4 - x 1) (x 6 - x 1) := by
    unfold oblX2; field_simp
  have e6 : oblX6 x 4 * det24 x = vol3 (x 0 - x 1) (x 2 - x 1) (x 4 - x 1) := by
    unfold oblX6; field_simp
  have h4 : vol3 (x 2 - x 0) (x 6 - x 0) (x 4 - x 0) = det24 x * (oblX0 x 4 + oblX2 x 4 - 1 + oblX6 x 4) := by
    have : det24 x * (oblX0 x 4 + oblX2 x 4 - 1 + oblX6 x 4) =
        oblX0 x 4 * det24 x + oblX2 x 4 * det24 x + oblX6 x 4 * det24 x - det24 x := by ring
    rw [this, e0, e2, e6]; unfold det24
    simp only [vol3, PiLp.sub_apply]; ring
  have h1 : vol3 (x 2 - x 0) (x 6 - x 0) (x 1 - x 0) = -det24 x := by
    unfold det24; simp only [vol3, PiLp.sub_apply]; ring
  rw [h4, h1]
  have : 0 < det24 x ^ 2 := by positivity
  linarith only [mul_pos this hS, this, hS]


/-- `e4 = x 4 - x 0` and `e5 = x 5 - x 0` are not parallel (given `0 < <e4,e5>`; facet `025`). -/
theorem b1tx2_W_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) : crs3 (x 4 - x 0) (x 5 - x 0) ≠ 0 := by
  intro h
  set e4 := x 4 - x 0 with he4
  set e5 := x 5 - x 0 with he5
  have h0 := congrArg (fun v : ℝ³ => v 0) h
  have h1 := congrArg (fun v : ℝ³ => v 1) h
  have h2 := congrArg (fun v : ℝ³ => v 2) h
  simp only [ca_crs0, ca_crs1, ca_crs2, PiLp.zero_apply] at h0 h1 h2
  have hv : ⟪e5, e5⟫ • e4 - ⟪e4, e5⟫ • e5 = 0 := by
    ext i
    fin_cases i
    · simp only [ca_inner]; simp
      linear_combination e5 1 * h2 - e5 2 * h1
    · simp only [ca_inner]; simp
      linear_combination e5 2 * h0 - e5 0 * h2
    · simp only [ca_inner]; simp
      linear_combination e5 0 * h1 - e5 1 * h0
  have hi := congrArg (fun v : ℝ³ => ⟪F.N 2, v⟫) hv
  have i4 : ⟪F.N 2, e4⟫ = F.f 2 (x 4) - F.f 2 (x 0) := F.inner_sub 2 4 0
  have i5 : ⟪F.N 2, e5⟫ = F.f 2 (x 5) - F.f 2 (x 0) := F.inner_sub 2 5 0
  simp only [inner_sub_right, inner_smul_right, inner_zero_right, i4, i5] at hi
  rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at hi
  have hn5 : 0 < ⟪e5, e5⟫ := by
    apply real_inner_self_pos.mpr
    intro h; rw [h] at hc; simp at hc
  have f4 := F.neg 2 4 (by decide)
  linarith only [mul_pos hn5 (neg_pos.mpr f4), hi, hn5, f4]

/-- **B1T class A is outside the open region.**  On the `S3` corner (`f3 x2 = f3 x6`) with
`f3 x1 < f3 x6` and the `e5`-tie `<x2 - x6, x5 - x0> = 0`, `0 < <x4 - x0, x5 - x0>` forces
`oblX0 x 4 < 1` and `oblX0 x 5 < 1`. -/
theorem b1tx2_s3_classA_not_open {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hlt : F.f 3 (x 1) < F.f 3 (x 6))
    (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) (htie : ⟪x 2 - x 6, x 5 - x 0⟫ = 0) :
    oblX0 x 4 < 1 ∧ oblX0 x 5 < 1 := by
  have T := type24OfFac F
  have hD : det24 x ≠ 0 := T.det_ne
  have hW := b1tx2_W_ne F hc
  have hside := b1tx2_side026 F
  have hne : x 6 - x 2 ≠ 0 := sub_ne_zero.mpr (Minimality.T24.Cell.pt7_x2_ne_x6 F).symm
  have i4 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have i5 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have id : ⟪F.N 3, x 6 - x 2⟫ = 0 := by
    rw [F.inner_sub]; linarith
  have ib : 0 < ⟪F.N 3, x 2 - x 1⟫ := by
    rw [F.inner_sub]; linarith
  have ip : ⟪F.N 3, x 2 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]
    have := F.neg 3 2 (by decide)
    linarith
  have ht : ⟪x 6 - x 2, x 5 - x 0⟫ = 0 := by
    rw [← neg_sub, inner_neg_left, htie]; simp
  obtain ⟨hI1, hI2⟩ := classA_core (x 4 - x 0) (x 5 - x 0) (x 6 - x 2) (x 2 - x 1) (x 2 - x 0)
    (F.N 3) hW i4 i5 id ib ip hc ht hne
  have e0 : oblX0 x 4 * det24 x = vol3 (x 4 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    unfold oblX0; field_simp
  have e0' : oblX0 x 5 * det24 x = vol3 (x 5 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    unfold oblX0; field_simp
  have g4 : (oblX0 x 4 - 1) * det24 x = vol3 (x 4 - x 0) (x 2 - x 1) (x 6 - x 2) := by
    rw [sub_mul, e0]; unfold det24; simp only [vol3, PiLp.sub_apply]; ring
  have g5 : (oblX0 x 5 - 1) * det24 x = vol3 (x 5 - x 0) (x 2 - x 1) (x 6 - x 2) := by
    rw [sub_mul, e0']; unfold det24; simp only [vol3, PiLp.sub_apply]; ring
  have hh4 : vol3 (x 2 - x 0) (x 6 - x 2) (x 4 - x 0) = vol3 (x 2 - x 0) (x 6 - x 0) (x 4 - x 0) := by
    simp only [vol3, PiLp.sub_apply]; ring
  have hh1 : vol3 (x 2 - x 0) (x 6 - x 0) (x 1 - x 0) = -det24 x := by
    unfold det24; simp only [vol3, PiLp.sub_apply]; ring
  rw [hh1] at hside
  rw [hh4] at hI2
  set H := vol3 (x 2 - x 0) (x 6 - x 0) (x 4 - x 0) with hH
  have hDH : 0 < det24 x * H := by linarith
  rw [← g5] at hI2
  rw [← g4, ← g5] at hI1
  have h5 : oblX0 x 5 - 1 < 0 := by
    by_contra hh; push Not at hh
    linarith only [mul_nonneg hh hDH.le, hI2, hh, hDH]
  have hn5 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    apply real_inner_self_pos.mpr
    intro h; rw [h] at hc; simp at hc
  refine ⟨?_, by linarith⟩
  by_contra hh; push Not at hh
  have h4' : 0 ≤ oblX0 x 4 - 1 := by linarith
  have : 0 ≤ (oblX0 x 4 - 1) * det24 x * H * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    have := mul_nonneg (mul_nonneg h4' hDH.le) hn5.le
    linarith only [this]
  have h2 : (oblX0 x 5 - 1) * det24 x * H < 0 := by linarith only [hI2]
  have h3 : (oblX0 x 4 - 1) * det24 x * H * ⟪x 5 - x 0, x 5 - x 0⟫ =
      ⟪x 4 - x 0, x 5 - x 0⟫ * ((oblX0 x 5 - 1) * det24 x * H) := by linear_combination H * hI1
  have h6 := mul_neg_of_pos_of_neg hc h2
  linarith

end Minimality.T24.OSpec
