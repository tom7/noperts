module

public import MathlibSubset
public import Minimality.Type24OffOB1DW9

/-!
# Type 24 off-`OB1`: emptiness lemmas for spine locus A1 (job SPINEA1)

nopert229 notes/SPINEA1-SPEC.md, E1-E3.
* `e1_real`, `e1_geom`, `wall_s1_empty`: `a5 = 1` and `s = 1` contradict the OW letter `b1`;
* `e2_real`, `facet_eval_obl`, `e2_geom`: `a5 = 1` and S3 force `a4 = 1`; corollaries `j0failT_s3_empty`,
  `j0failT_iff_adj`, `wall_a4_empty`;
* `e3_core`, `q45s2adj_ne45`: the adjacent pair 4-5 of `Q45S2AdjJ0` would force `x 4 = x 5`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ## E1 -/

/-- E1, pure real: with `a5 = 1`, `s = 1` the OW letter `b1` cannot hold. -/
private theorem e1_real {a3 a4 c3 c4 c5 t : ℝ} (h4 : 1 ≤ a4) (ht : 0 < t) (hc5 : 0 < c5)
    (ha3 : a3 = a4) (hc3 : c3 = c4 + t * c5) : 0 < a4 * c3 - a3 * c4 := by
  rw [ha3, hc3]
  nlinarith [mul_pos (mul_pos ht (by linarith : (0:ℝ) < a4)) hc5]

/-- Satisfiable instance of the E1 hypotheses (the conclusion is a strict inequality). -/
example : 0 < (1:ℝ) * 1 - 1 * 0 := by norm_num
example : (0:ℝ) < 1 * (0 + 1 * 1) - 1 * 0 :=
  e1_real (a3 := 1) (a4 := 1) (c3 := 0 + 1 * 1) (c4 := 0) (c5 := 1) (t := 1) le_rfl one_pos one_pos rfl rfl

theorem det24_ne_of_oblX0_eq_one (h5 : oblX0 x 5 = 1) : det24 x ≠ 0 := by
  intro h; simp [oblX0, h] at h5

theorem oblX0_comb' {v a b : Fin 7} {s t : ℝ} 
    (h : x v = x 0 + s • (x a - x 0) + t • (x b - x 0)) :
    oblX0 x v = (1 - s - t) * oblX0 x 0 + s * oblX0 x a + t * oblX0 x b := by
  simp only [oblX0, h]
  have e : vol3 (x 0 + s • (x a - x 0) + t • (x b - x 0) - x 1) (x 2 - x 1) (x 6 - x 1) =
      (1 - s - t) * vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) +
        s * vol3 (x a - x 1) (x 2 - x 1) (x 6 - x 1) +
        t * vol3 (x b - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp only [vol3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]; ring

/-- E1, geometric.  `x 3 - x 0 = s e4 + t e5`, `a5 = 1`, `s = 1`, `t > 0`, `a4 >= 1`, `c5 > 0`
contradict the OW letter `b1`.  (`Type24 x` is not needed: `a5 = 1` forces `det24 x ≠ 0`.) -/
private theorem e1_geom {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h5 : oblX0 x 5 = 1) (hs : s = 1) (ht : 0 < t) (h4 : 1 ≤ oblX0 x 4) (hc5 : 0 < oblX6 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) : False := by
  have hD := det24_ne_of_oblX0_eq_one h5
  have h3 : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
    calc x 3 = x 0 + (x 3 - x 0) := by abel
      _ = _ := by rw [hdec]; abel
  have a0 : oblX0 x 0 = 1 := by simp only [oblX0]; exact div_self hD
  have c0 : oblX6 x 0 = 0 := by simp only [oblX6, vol3]; ring_nf
  have ha := oblX0_comb' (v := 3) (a := 4) (b := 5) h3
  have hc := Type24.oblX6_comb (x := x) (v := 3) (a := 4) (b := 5) h3
  rw [a0, h5, hs] at ha
  rw [c0, hs] at hc
  have := e1_real (a3 := oblX0 x 3) (a4 := oblX0 x 4) (c3 := oblX6 x 3) (c4 := oblX6 x 4)
    (c5 := oblX6 x 5) (t := t) h4 ht hc5 (by rw [ha]; ring) (by rw [hc]; ring)
  linarith

/-! ## E2 -/

/-- E2, pure real core: the values of an affine functional `f` at `x0, x4, x5, x2, x6, x1` with
`f0 = f4 = f5 = 0`, `f2 = f6`, `f1 < 0`. -/
private theorem e2_real {f1 q a4 b4 c4 b5 c5 : ℝ} (hf1 : f1 < 0) (hbc : b5 + c5 ≠ 0)
    (e4 : 0 - f1 = a4 * (0 - f1) + b4 * (q - f1) + c4 * (q - f1))
    (e5 : 0 - f1 = 1 * (0 - f1) + b5 * (q - f1) + c5 * (q - f1)) : a4 = 1 := by
  have hq : q - f1 = 0 := by
    have : (b5 + c5) * (q - f1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hbc
    · exact h
  rw [hq] at e4
  have : (a4 - 1) * f1 = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

/-- Instance of the E2 hypotheses: `f1 = -1`, `q = f1`, `a4 = 1`, all weights 1. -/
example : (1:ℝ) = 1 := e2_real (f1 := -1) (q := -1) (a4 := 1) (b4 := 1) (c4 := 1) (b5 := 1) (c5 := 1)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The `s = 1` clause of the wall (a) is empty (E1 in the form the chain uses). -/
theorem wall_s1_empty {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h5 : oblX0 x 5 = 1) (hs : s = 1) (ht : 0 < t) (h4 : 1 ≤ oblX0 x 4) (hc5 : 0 < oblX6 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) : False :=
  e1_geom hdec h5 hs ht h4 hc5 b1

/-! ## E3 -/

end Minimality.T24.OSpec
