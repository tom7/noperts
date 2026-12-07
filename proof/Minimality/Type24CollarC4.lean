/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24CollarI1R

@[expose] public section

/-!
# `c4 > 1` on the collar (`c4_gt_one_collar`) and the collar-i1 emptiness with `c4` derived

On `S0xFac 9 s0x_S24 x` with Lemma M (`s, t > 0`), `g3 : F.f 6 (x 6) < F.f 6 (x 4)`,
`g5 : F.f 2 (x 3) < F.f 2 (x 6)`, `g6 : F.f 8 (x 5) < F.f 8 (x 2)`: `1 < c4`.
Facets: 2 = 025, 3 = 0345, 6 = 235, 8 = 346, 0 = 012.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.CollarI1T

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarI1

/-- An affine facet functional is determined by its values at a frame. -/
theorem f_lin {x : Fin 7 → ℝ³} {m : ℕ} {S : Fin m → Finset (Fin 7)} (F : S0xFac m S x)
    (v p q r : Fin 7) (hE : (frameE x v p q r).det ≠ 0) (k : Fin m) (i : Fin 7) :
    F.f k (x i) = F.f k (x v) + frameY x v p q r i 0 * (F.f k (x p) - F.f k (x v))
      + frameY x v p q r i 1 * (F.f k (x q) - F.f k (x v))
      + frameY x v p q r i 2 * (F.f k (x r) - F.f k (x v)) := by
  have h := frame_eq x v p q r hE i
  have h1 : x i - x v = emb (frameE x v p q r) (frameY x v p q r i) := by rw [h]; abel
  have e := F.inner_sub k i v
  have ep := F.inner_sub k p v
  have eq' := F.inner_sub k q v
  have er := F.inner_sub k r v
  rw [h1] at e
  simp only [emb, PiLp.inner_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply,
    WithLp.ofLp_toLp, RCLike.inner_apply] at e ep eq' er
  linear_combination (-1 : ℝ) * e + frameY x v p q r i 0 * ep + frameY x v p q r i 1 * eq'
    + frameY x v p q r i 2 * er

theorem u_pos_core (s t a1 a2 a3 c0 c4 c6 d0 d5 : ℝ) (hs : 1 ≤ s) (ht : 0 < t)
    (hc0 : c0 < 0) (hd5 : d5 < 0)
    (hc4 : s * c4 = (s + t - 1) * c0) (hd0 : (s + t - 1) * d0 = t * d5)
    (hf6 : c0 * (1 - a1 - a2 - a3) + a1 * c4 + a3 * c6 = 0)
    (hg3 : c6 < c4) (hg6 : d5 < d0 * (1 - a1 - a2 - a3) + a2 * d5) (ha3 : 0 < a3) :
    0 < a1 + a3 := by
  have hst : 0 < s + t - 1 := by nlinarith
  have hspos : 0 < s := by linarith
  -- T6 = t u + (s-1)(1-a2) > 0
  have T6 : 0 < t * (a1 + a3) + (s - 1) * (1 - a2) := by
    have h1 : (s + t - 1) * d5 < (s + t - 1) * (d0 * (1 - a1 - a2 - a3) + a2 * d5) :=
      mul_lt_mul_of_pos_left hg6 hst
    have h2 : d5 * ((s + t - 1) - t * (1 - a1 - a2 - a3) - a2 * (s + t - 1)) < 0 := by
      have : (s + t - 1) * (d0 * (1 - a1 - a2 - a3) + a2 * d5) =
          t * d5 * (1 - a1 - a2 - a3) + a2 * (s + t - 1) * d5 := by
        linear_combination (1 - a1 - a2 - a3) * hd0
      nlinarith
    have h3 : (s + t - 1) - t * (1 - a1 - a2 - a3) - a2 * (s + t - 1) =
        t * (a1 + a3) + (s - 1) * (1 - a2) := by ring
    rw [h3] at h2
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hd5.le hh]
  -- T3 = (1-t) u + s (a2-1) > 0
  have T3 : 0 < (1 - t) * (a1 + a3) + s * (a2 - 1) := by
    have h1 : a3 * c6 < a3 * c4 := mul_lt_mul_of_pos_left hg3 ha3
    have h2 : c0 * (1 - a1 - a2 - a3) + (a1 + a3) * c4 > 0 := by nlinarith
    -- multiply by s
    have h3 : s * (c0 * (1 - a1 - a2 - a3) + (a1 + a3) * c4) > 0 := mul_pos hspos h2
    have h4 : s * (c0 * (1 - a1 - a2 - a3) + (a1 + a3) * c4) =
        c0 * (s * (1 - a1 - a2 - a3) + (a1 + a3) * (s + t - 1)) := by
      linear_combination (a1 + a3) * hc4
    have h5 : s * (1 - a1 - a2 - a3) + (a1 + a3) * (s + t - 1) =
        -((1 - t) * (a1 + a3) + s * (a2 - 1)) := by ring
    rw [h4, h5] at h3
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hc0.le hh]
  have hid : (s + t - 1) * (a1 + a3) =
      s * (t * (a1 + a3) + (s - 1) * (1 - a2)) + (s - 1) * ((1 - t) * (a1 + a3) + s * (a2 - 1)) := by
    ring
  have : 0 < (s + t - 1) * (a1 + a3) := by
    rw [hid]
    have := mul_pos hspos T6
    have := mul_nonneg (sub_nonneg.mpr hs) T3.le
    linarith
  exact pos_of_mul_pos_right this hst.le

theorem frameE_0456_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    (frameE x 0 4 5 6).det ≠ 0 := by
  have hE := frameE_det_ne_of_fac F
  have hneg := d046_neg F 3 (Or.inr (Or.inr (Or.inl rfl)))
  simp only at hneg
  have hd := det3_of hE (frameY x 1 0 2 6) (fun _ => rfl) 3 0 4 0 6 0
  have hneg' : (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 0, frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0]).det < 0 := by
    have hcyc : (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 0, frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0]).det =
        (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0, frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 3 - frameY x 1 0 2 6 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [hcyc]; exact hneg
  have hne : det3 (x 3 - x 0) (x 4 - x 0) (x 6 - x 0) ≠ 0 := by
    rw [hd]; exact mul_ne_zero hE hneg'.ne
  rw [frame_det]
  intro h0
  apply hne
  have hx3' : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hx3
  rw [hx3']
  have : det3 (s • (x 4 - x 0) + t • (x 5 - x 0)) (x 4 - x 0) (x 6 - x 0) =
      -t * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h0' : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) = 0 := by
    simp only [Minimality.Split.det3, det3_expand] at h0 ⊢; linarith
  rw [this, h0']; ring

/-- Step 1: `F.f 2 (x 4) < F.f 2 (x 6)`. -/
theorem f2_x4_lt_x6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg3 : F.f 6 (x 6) < F.f 6 (x 4)) (hg5 : F.f 2 (x 3) < F.f 2 (x 6))
    (hg6 : F.f 8 (x 5) < F.f 8 (x 2)) : F.f 2 (x 4) < F.f 2 (x 6) := by
  have hE := frameE_0456_ne F hx3
  have hdot : ∀ k : Fin 9, F.f k (x 3) - F.f k (x 0) =
      s * (F.f k (x 4) - F.f k (x 0)) + t * (F.f k (x 5) - F.f k (x 0)) := by
    intro k
    have h : ⟪F.N k, x 3 - x 0⟫ = s * ⟪F.N k, x 4 - x 0⟫ + t * ⟪F.N k, x 5 - x 0⟫ := by
      rw [hx3, inner_add_right, inner_smul_right, inner_smul_right]
    rw [F.inner_sub, F.inner_sub, F.inner_sub] at h
    exact h
  have l2 := f_lin F 0 4 5 6 hE 2 2
  have l3 := f_lin F 0 4 5 6 hE 3 2
  have l6 := f_lin F 0 4 5 6 hE 6 2
  have l8 := f_lin F 0 4 5 6 hE 8 2
  have d2 := hdot 2
  have d6 := hdot 6
  have d8 := hdot 8
  rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at l2
  rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at d2
  have h3x2 := F.neg 3 2 (by decide)
  have h3x6 := F.neg 3 6 (by decide)
  rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide), F.zero 3 5 (by decide)] at l3
  rw [F.zero 6 2 (by decide), F.zero 6 5 (by decide)] at l6
  rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at d6
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at l8
  rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at d8
  have hn2a := F.neg 2 4 (by decide)
  have hn2b := F.neg 2 6 (by decide)
  have hc0 := F.neg 6 0 (by decide)
  have hd5 := F.neg 8 5 (by decide)
  set a1 := frameY x 0 4 5 6 2 0
  set a2 := frameY x 0 4 5 6 2 1
  set a3 := frameY x 0 4 5 6 2 2
  have ha3 : 0 < a3 := by
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hh h3x6.le]
  by_cases hs1 : s ≤ 1
  · nlinarith
  · push Not at hs1
    have hu : 0 < a1 + a3 := by
      refine u_pos_core s t a1 a2 a3 (F.f 6 (x 0)) (F.f 6 (x 4)) (F.f 6 (x 6)) (F.f 8 (x 0))
        (F.f 8 (x 5)) hs1.le ht hc0 hd5 ?_ ?_ ?_ hg3 ?_ ha3
      · linarith
      · linarith
      · linarith
      · linarith
    nlinarith

/-- **`c4 > 1` on the collar.** -/
theorem c4_gt_one_collar {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg3 : F.f 6 (x 6) < F.f 6 (x 4)) (hg5 : F.f 2 (x 3) < F.f 2 (x 6))
    (hg6 : F.f 8 (x 5) < F.f 8 (x 2)) :
    1 < frameY x 1 0 2 6 4 2 := by
  have hstep := f2_x4_lt_x6 F ht hx3 hg3 hg5 hg6
  have hE := frameE_det_ne_of_fac F
  have hdet : ∀ a b c d e f : Fin 7, vol3 (x a - x b) (x c - x d) (x e - x f) =
      (frameE x 1 0 2 6).det *
        (Matrix.of ![frameY x 1 0 2 6 a - frameY x 1 0 2 6 b, frameY x 1 0 2 6 c - frameY x 1 0 2 6 d,
          frameY x 1 0 2 6 e - frameY x 1 0 2 6 f]).det := by
    intro a b c d e f
    have : vol3 (x a - x b) (x c - x d) (x e - x f) = det3 (x a - x b) (x c - x d) (x e - x f) := by
      simp only [vol3, det3_expand]; ring
    rw [this]
    exact det3_of hE (frameY x 1 0 2 6) (fun _ => rfl) a b c d e f
  have hside := Minimality.T24.OSpec.b1tx2_side026 F
  have hs1 := hdet 2 0 6 0 1 0
  have hs4 := hdet 2 0 6 0 4 0
  obtain ⟨a3, b3, c3, a4, b4, c4, hY⟩ := collar_bridge F ht hx3
  have hE2 : 0 < (frameE x 1 0 2 6).det ^ 2 := by positivity
  rw [hs1, hs4] at hside
  rw [hY] at hside
  generalize (frameE x 1 0 2 6).det = dE at hside hE2
  simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply] at hside
  have hNp : 0 < a4 + b4 + c4 - 1 := by
    have key : 0 < dE ^ 2 * (a4 + b4 + c4 - 1) := by nlinarith [hside]
    exact (mul_pos_iff_of_pos_left hE2).mp key
  have l := f_lin F 1 0 2 6 hE 2 4
  rw [hY] at l
  simp only [collarPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at l
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at l
  have hq := F.neg 2 1 (by decide)
  have hp6 := F.neg 2 6 (by decide)
  rw [hY]
  simp only [collarPt, Matrix.cons_val]
  by_contra hh
  push Not at hh
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) hp6.le, mul_pos hNp (neg_pos.mpr hq)]

/-- **Collar i = 1 is empty**, with `c4 >= 1` derived from `g3, g5, g6` (`c4_gt_one_collar`). -/
theorem collar_i1_empty_C {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hg3 : F.f 6 (x 6) < F.f 6 (x 4)) (hg5 : F.f 2 (x 3) < F.f 2 (x 6))
    (hg6 : F.f 8 (x 5) < F.f 8 (x 2))
    (hFA : pairG (frameGram x 1 0 2 6)
      (pivC (rhoFA (frameY x 1 0 2 6)) (sigFA (frameY x 1 0 2 6))) ≤ 0)
    (hFD : pairG (frameGram x 1 0 2 6)
      (pivC (rhoFD (frameY x 1 0 2 6)) (sigFD (frameY x 1 0 2 6))) ≤ 0)
    (hL11 : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 1 0) ≤ 0)
    (hL21 : 0 ≤ pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 1 0))
    (hL23 : 0 ≤ pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 2 0)) : False :=
  collar_i1_empty_R F hC hs ht hx3 hg1 (c4_gt_one_collar F ht hx3 hg3 hg5 hg6).le hFA hFD hL11 hL21 hL23

end Minimality.T24.CollarI1T
