module

public import Minimality.Type24TailLabels

/-!
# Type24TailF2 (`OB1-TAIL-F2.md` / `OB1-TAIL-ASYM.md`, sec. 7)

Derives the four remaining tail inequalities `hg0` (`1 < oblX2 x 3`), `hg4` (`1 < oblX6 x 3`),
`hg2` (`1 < t`), and `hg7` (`1 < s`) from `S0xFac 9 s0x_S24 x`, `CbarIn x`, the Lemma-M
decomposition `x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)` (`0 < s, 0 < t`), and the
core four depth comparisons `g1, g3, g5, g6` (plus the strictness disjunctions for `1 < t`
and `1 < s`, which are tight on the double-tie strata `{t = 1, g1 = g3 = 0}` and
`{s = 1, g5 = g6 = 0}`).

Main results:
- `b3_gt_one`: `g1` + `CbarIn` → `1 < oblX2 x 3` (via `(Ib)` / `T.side046`).
- `c3_gt_one`: `g5` + `CbarIn` → `1 < oblX6 x 3` (via `(Ic)` / `T.side025`).
- `t_ge_one` / `t_gt_one`: `g1` + `g3` (+ strictness disjunction) → `1 ≤ t` / `1 < t`
  (via `(Iu)` and `(It)`).
- `s_ge_one` / `s_gt_one`: `g5` + `g6` (+ strictness disjunction) → `1 ≤ s` / `1 < s`
  (via `(Iu)` and `(Is)`).
- `edgeLeaf_L1_of_T` / `edgeLeaf_L2_of_T`: corollaries of `edgeLeaf_L1_of_tail` /
  `edgeLeaf_L2_of_tail` with `hg0, hg2, hg4, hg7` eliminated.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset Minimality Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels

namespace Minimality.T24.TailF2

/-! ### 1. Local determinant & oblique-coordinate helpers -/

private noncomputable def det3 (a b c : ℝ³) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

private theorem det3_expand (a b c : ℝ³) :
    det3 a b c = a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
      a 2 * (b 0 * c 1 - b 1 * c 0) := rfl

private theorem vol3_eq_det3 (a b c : ℝ³) : vol3 a b c = det3 a b c := by
  simp only [vol3, det3_expand]

private theorem inner_det3_cramer (n v1 v2 w u : ℝ³)
    (h1 : ⟪n, v1⟫ = 0) (h2 : ⟪n, v2⟫ = 0) :
    ⟪n, u⟫ * det3 v1 v2 w = ⟪n, w⟫ * det3 v1 v2 u := by
  simp only [det3_expand, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three] at h1 h2 ⊢
  linear_combination
    (w 1 * u 2 - w 2 * u 1) * (v2 0 * h1 - v1 0 * h2) +
    (w 2 * u 0 - w 0 * u 2) * (v2 1 * h1 - v1 1 * h2) +
    (w 0 * u 1 - w 1 * u 0) * (v2 2 * h1 - v1 2 * h2)

private theorem face_det3_eq {x : Fin 7 → ℝ³} {S : Finset (Fin 7)} (F : Face16 x S)
    (j1 j2 j3 w a b : Fin 7) (hj1 : j1 ∈ S) (hj2 : j2 ∈ S) (hj3 : j3 ∈ S) :
    ⟪F.N, x a - x b⟫ * det3 (x j2 - x j1) (x j3 - x j1) (x w - x j1) =
      F.f (x w) * det3 (x j2 - x j1) (x j3 - x j1) (x a - x b) := by
  have h1 : ⟪F.N, x j2 - x j1⟫ = 0 := by rw [← F.hN, F.zero j2 hj2, F.zero j1 hj1, sub_self]
  have h2 : ⟪F.N, x j3 - x j1⟫ = 0 := by rw [← F.hN, F.zero j3 hj3, F.zero j1 hj1, sub_self]
  have hcr := inner_det3_cramer F.N (x j2 - x j1) (x j3 - x j1) (x w - x j1) (x a - x b) h1 h2
  rw [← F.hN (x w) (x j1), F.zero j1 hj1, sub_zero] at hcr
  exact hcr

private theorem s0x_det3_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (t : Fin 9) (j1 j2 j3 w a b : Fin 7)
    (hj1 : j1 ∈ s0x_S24 t) (hj2 : j2 ∈ s0x_S24 t) (hj3 : j3 ∈ s0x_S24 t) :
    ⟪F.N t, x a - x b⟫ * det3 (x j2 - x j1) (x j3 - x j1) (x w - x j1) =
      F.f t (x w) * det3 (x j2 - x j1) (x j3 - x j1) (x a - x b) := by
  have h1 : ⟪F.N t, x j2 - x j1⟫ = 0 := by rw [F.inner_sub, F.zero t j2 hj2, F.zero t j1 hj1, sub_self]
  have h2 : ⟪F.N t, x j3 - x j1⟫ = 0 := by rw [F.inner_sub, F.zero t j3 hj3, F.zero t j1 hj1, sub_self]
  have hcr := inner_det3_cramer (F.N t) (x j2 - x j1) (x j3 - x j1) (x w - x j1) (x a - x b) h1 h2
  rw [F.inner_sub t w j1, F.zero t j1 hj1, sub_zero] at hcr
  exact hcr

private theorem oblX0_2 {x : Fin 7 → ℝ³} : oblX0 x 2 = 0 := by
  rw [oblX0, vol3_eq_det3]
  have hz : det3 (x 2 - x 1) (x 2 - x 1) (x 6 - x 1) = 0 := by
    simp only [det3_expand]; ring
  rw [hz, zero_div]

private theorem oblX2_2 {x : Fin 7 → ℝ³} (hd : det24 x ≠ 0) : oblX2 x 2 = 1 := by
  rw [oblX2, ← det24, div_self hd]

private theorem oblX6_2 {x : Fin 7 → ℝ³} : oblX6 x 2 = 0 := by
  rw [oblX6, vol3_eq_det3]
  have hz : det3 (x 0 - x 1) (x 2 - x 1) (x 2 - x 1) = 0 := by
    simp only [det3_expand]; ring
  rw [hz, zero_div]

private theorem oblX0_6 {x : Fin 7 → ℝ³} : oblX0 x 6 = 0 := by
  rw [oblX0, vol3_eq_det3]
  have hz : det3 (x 6 - x 1) (x 2 - x 1) (x 6 - x 1) = 0 := by
    simp only [det3_expand]; ring
  rw [hz, zero_div]

private theorem oblX2_6 {x : Fin 7 → ℝ³} : oblX2 x 6 = 0 := by
  rw [oblX2, vol3_eq_det3]
  have hz : det3 (x 0 - x 1) (x 6 - x 1) (x 6 - x 1) = 0 := by
    simp only [det3_expand]; ring
  rw [hz, zero_div]

private theorem oblX6_6 {x : Fin 7 → ℝ³} (hd : det24 x ≠ 0) : oblX6 x 6 = 1 := by
  rw [oblX6, ← det24, div_self hd]

/-! ### 2. `g0` (`1 < oblX2 x 3`) from `g1` (`(Ib)`), and `g4` (`1 < oblX6 x 3`) from `g5` (`(Ic)`) -/

/-- **(`g0` from `g1` via `(Ib)`):**
`F.f 4 (x 3) ≤ F.f 4 (x 2)` and `CbarIn x` imply `1 < oblX2 x 3`. -/
theorem b3_gt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) : 1 < oblX2 x 3 := by
  let T := type24OfFac F
  have h3 := T.side046 3
  have h2 := T.side046 2
  rw [oblX0_2, oblX2_2 T.det_ne, oblX6_2] at h2
  have hf1 : T.t046.f (x 1) < 0 := T.t046.neg 1 (by decide)
  have hle : T.t046.f (x 3) ≤ T.t046.f (x 2) := by simpa [T, type24OfFac, face16OfFac] using hg1
  have hmul : (-T.t046.f (x 1)) * (omega4 x * (oblX2 x 3 - 1) - (oblX0 x 3 + oblX6 x 3)) =
      T.t046.f (x 2) - T.t046.f (x 3) := by
    rw [h3, h2]; ring
  have hpos_diff : 0 ≤ (-T.t046.f (x 1)) * (omega4 x * (oblX2 x 3 - 1) - (oblX0 x 3 + oblX6 x 3)) := by
    linarith
  have hge : oblX0 x 3 + oblX6 x 3 ≤ omega4 x * (oblX2 x 3 - 1) := by
    have := nonneg_of_mul_nonneg_right hpos_diff (neg_pos.mpr hf1)
    linarith
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hc3 : 0 < oblX6 x 3 := T.X6_pos (by decide)
  have hω4 : 0 < omega4 x := hC.2.1
  have hprod : 0 < omega4 x * (oblX2 x 3 - 1) := by linarith
  have hb3 : 0 < oblX2 x 3 - 1 := pos_of_mul_pos_right hprod hω4.le
  linarith

/-- **(`g4` from `g5` via `(Ic)`):**
`F.f 2 (x 3) ≤ F.f 2 (x 6)` and `CbarIn x` imply `1 < oblX6 x 3`. -/
theorem c3_gt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) : 1 < oblX6 x 3 := by
  let T := type24OfFac F
  have h3 := T.side025 3
  have h6 := T.side025 6
  rw [oblX0_6, oblX2_6, oblX6_6 T.det_ne] at h6
  have hf1 : T.t025.f (x 1) < 0 := T.t025.neg 1 (by decide)
  have hle : T.t025.f (x 3) ≤ T.t025.f (x 6) := by simpa [T, type24OfFac, face16OfFac] using hg5
  have hmul : (-T.t025.f (x 1)) * (omega5 x * (oblX6 x 3 - 1) - (oblX0 x 3 + oblX2 x 3)) =
      T.t025.f (x 6) - T.t025.f (x 3) := by
    rw [h3, h6]; ring
  have hpos_diff : 0 ≤ (-T.t025.f (x 1)) * (omega5 x * (oblX6 x 3 - 1) - (oblX0 x 3 + oblX2 x 3)) := by
    linarith
  have hge : oblX0 x 3 + oblX2 x 3 ≤ omega5 x * (oblX6 x 3 - 1) := by
    have := nonneg_of_mul_nonneg_right hpos_diff (neg_pos.mpr hf1)
    linarith
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hb3 : 0 < oblX2 x 3 := T.X2_pos (by decide)
  have hω5 : 0 < omega5 x := hC.2.2.1
  have hprod : 0 < omega5 x * (oblX6 x 3 - 1) := by linarith
  have hc3 : 0 < oblX6 x 3 - 1 := pos_of_mul_pos_right hprod hω5.le
  linarith

/-! ### 3. `g2` (`1 ≤ t` / `1 < t`) via `(Iu)` and `(It)` -/

private theorem u_pos_of_decomp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < s + t - 1 := by
  have hdot : ⟪F.N 6, x 3 - x 0⟫ = s * ⟪F.N 6, x 4 - x 0⟫ + t * ⟪F.N 6, x 5 - x 0⟫ := by
    rw [hx3, inner_add_right, inner_smul_right, inner_smul_right]
  rw [F.inner_sub 6 3 0, F.inner_sub 6 4 0, F.inner_sub 6 5 0,
    F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at hdot
  have hIu : (s + t - 1) * (-F.f 6 (x 0)) = s * (-F.f 6 (x 4)) := by
    linear_combination -hdot
  have hf0 : 0 < -F.f 6 (x 0) := neg_pos.mpr (F.neg 6 0 (by decide))
  have hf4 : 0 < -F.f 6 (x 4) := neg_pos.mpr (F.neg 6 4 (by decide))
  have hrhs : 0 < (s + t - 1) * (-F.f 6 (x 0)) := by rw [hIu]; exact mul_pos hs hf4
  exact pos_of_mul_pos_left hrhs hf0.le

private theorem it_det3_id {x : Fin 7 → ℝ³} {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    t * det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 4) +
      (s + t - 1) * det3 (x 4 - x 0) (x 6 - x 0) (x 3 - x 2) =
      (t - 1) * det3 (x 3 - x 2) (x 4 - x 2) (x 6 - x 2) := by
  have hx5 : t • (x 5 - x 0) = (x 3 - x 0) - s • (x 4 - x 0) := by
    rw [hx3]; abel
  have h52 : t • (x 5 - x 2) = (x 3 - x 0) - s • (x 4 - x 0) + t • (x 0 - x 2) := by
    calc t • (x 5 - x 2) = t • ((x 5 - x 0) + (x 0 - x 2)) := by abel_nf
      _ = t • (x 5 - x 0) + t • (x 0 - x 2) := smul_add _ _ _
      _ = (x 3 - x 0) - s • (x 4 - x 0) + t • (x 0 - x 2) := by rw [hx5]
  have hmul : t * det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 4) =
      det3 (x 3 - x 2) (t • (x 5 - x 2)) (x 6 - x 4) := by
    simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hmul, h52]
  simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem b4_c5_lt_c4_b5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    oblX2 x 4 * oblX6 x 5 < oblX6 x 4 * oblX2 x 5 := by
  have T := type24OfFac F
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hω4 : 0 < omega4 x := hC.2.1
  have hω5 : 0 < omega5 x := hC.2.2.1
  have eq4 : oblX0 x 4 + oblX6 x 4 - 1 = omega4 x * oblX2 x 4 := by have := T.eq4; linarith
  have eq5 : oblX0 x 5 + oblX2 x 5 - 1 = omega5 x * oblX6 x 5 := by have := T.eq5; linarith
  have lt2_4 : oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 < 1 := by
    have := T.lt025 (v := 4) (by decide); linarith
  have lt4_5 : oblX0 x 5 + oblX6 x 5 - omega4 x * oblX2 x 5 < 1 := by
    have := T.lt046 (v := 5) (by decide); linarith
  have h1 : (1 + omega4 x) * oblX2 x 4 < (1 + omega5 x) * oblX6 x 4 := by linarith
  have h2 : (1 + omega5 x) * oblX6 x 5 < (1 + omega4 x) * oblX2 x 5 := by linarith
  have hp1 : 0 < 1 + omega4 x := by linarith
  have hp2 : 0 < 1 + omega5 x := by linarith
  have hprod : ((1 + omega4 x) * oblX2 x 4) * ((1 + omega5 x) * oblX6 x 5) <
      ((1 + omega5 x) * oblX6 x 4) * ((1 + omega4 x) * oblX2 x 5) :=
    mul_lt_mul h1 h2.le (mul_pos hp2 hc5) (mul_pos hp2 hc4).le
  have hfact : (1 + omega4 x) * (1 + omega5 x) * (oblX2 x 4 * oblX6 x 5) <
      (1 + omega4 x) * (1 + omega5 x) * (oblX6 x 4 * oblX2 x 5) := by linarith
  exact lt_of_mul_lt_mul_left hfact (mul_pos hp1 hp2).le

private theorem det3_AB_x1x0_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 < det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 1 - x 0) := by
  have T := type24OfFac F
  have h4 : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1) := by
    have := T.rep 4
    calc x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
      _ = _ := by rw [this]; module
  have h5 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
      oblX6 x 5 • (x 6 - x 1) := by
    have := T.rep 5
    calc x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
      _ = _ := by rw [this]; module
  have h10 : x 1 - x 0 = -(x 0 - x 1) := by abel
  have hdet : det3 (x 4 - x 0) (x 5 - x 0) (x 1 - x 0) =
      (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) * det24 x := by
    rw [h4, h5, h10, det24, vol3_eq_det3]
    simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]
    ring
  rw [hdet]
  have hlt := b4_c5_lt_c4_b5 F hC
  have hd2 : 0 < det24 x * det24 x := mul_self_pos.mpr T.det_ne
  nlinarith

private theorem det3_AB_x0x2_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2) < 0 := by
  have h10 := det3_AB_x1x0_pos F hC
  have hcr := s0x_det3_eq F 3 0 4 5 1 0 2 (by decide) (by decide) (by decide)
  have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hf02 : 0 < ⟪F.N 3, x 0 - x 2⟫ := by
    rw [F.inner_sub, F.zero 3 0 (by decide), zero_sub, neg_pos]
    exact F.neg 3 2 (by decide)
  have hmul : (det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2)) * (-F.f 3 (x 1)) =
      -(⟪F.N 3, x 0 - x 2⟫ * (det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 1 - x 0))) := by
    linear_combination det24 x * hcr
  have hrhs : -(⟪F.N 3, x 0 - x 2⟫ * (det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 1 - x 0))) < 0 := by
    linarith [mul_pos hf02 h10]
  rw [← hmul] at hrhs
  exact neg_of_mul_neg_left hrhs (by linarith)

private theorem det3_235_x0x2_pos' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < det24 x * det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2) := by
  have h52 : x 5 - x 2 = (x 5 - x 0) + (x 0 - x 2) := by abel
  have h32 : x 3 - x 2 = s • (x 4 - x 0) + t • (x 5 - x 0) + (x 0 - x 2) := by
    calc x 3 - x 2 = (x 3 - x 0) + (x 0 - x 2) := by abel
      _ = _ := by rw [hx3]
  have hdet : det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2) =
      -(s * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2)) := by
    rw [h52, h32]
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdet]
  have : det24 x * (-(s * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2))) =
      s * (-(det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2))) := by ring
  rw [this]
  exact mul_pos hs (neg_pos.mpr (det3_AB_x0x2_neg F hC))

private theorem det3_236_x4_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    det24 x * det3 (x 3 - x 2) (x 4 - x 2) (x 6 - x 2) < 0 := by
  have T := type24OfFac F
  have hcr := face_det3_eq T.t236 2 3 6 1 4 2 (by decide) (by decide) (by decide)
  have h3 : x 3 - x 2 = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1) • (x 2 - x 1) +
      oblX6 x 3 • (x 6 - x 1) := by
    have := T.rep 3
    calc x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
      _ = _ := by rw [this]; module
  have h62 : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have h12 : x 1 - x 2 = -(x 2 - x 1) := by abel
  have hdet1 : det3 (x 3 - x 2) (x 6 - x 2) (x 1 - x 2) = oblX0 x 3 * det24 x := by
    rw [h3, h62, h12, det24, vol3_eq_det3]
    simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]
    ring
  have hperm : det3 (x 3 - x 2) (x 6 - x 2) (x 4 - x 2) =
      -det3 (x 3 - x 2) (x 4 - x 2) (x 6 - x 2) := by
    simp only [det3_expand]; ring
  rw [hdet1, hperm] at hcr
  have hN4 : ⟪T.t236.N, x 4 - x 2⟫ = T.t236.f (x 4) := by
    rw [← T.t236.hN, T.t236.zero 2 (by decide), sub_zero]
  rw [hN4] at hcr
  have hf1 : T.t236.f (x 1) < 0 := T.t236.neg 1 (by decide)
  have hf4 : T.t236.f (x 4) < 0 := T.t236.neg 4 (by decide)
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hd2 : 0 < det24 x * det24 x := mul_self_pos.mpr T.det_ne
  have hmul' : (-T.t236.f (x 1)) * (det24 x * det3 (x 3 - x 2) (x 4 - x 2) (x 6 - x 2)) =
      T.t236.f (x 4) * oblX0 x 3 * (det24 x * det24 x) := by
    linear_combination -det24 x * hcr
  have hlhs_neg : (-T.t236.f (x 1)) * (det24 x * det3 (x 3 - x 2) (x 4 - x 2) (x 6 - x 2)) < 0 := by
    rw [hmul']
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hf4 ha3) hd2
  exact neg_of_mul_neg_right hlhs_neg (neg_pos.mpr hf1).le

/-- **(`t ≥ 1` from `g1` and `g3` via `(Iu)` and `(It)`):** -/
theorem t_ge_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4)) :
    1 ≤ t := by
  have T := type24OfFac F
  have hu : 0 < s + t - 1 := u_pos_of_decomp F hs hx3
  have h235 := det3_235_x0x2_pos' F hC hs hx3
  -- Term 1: `det24 x * det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 4) ≤ 0`
  have hcr6 := s0x_det3_eq F 6 2 5 3 0 6 4 (by decide) (by decide) (by decide)
  have hperm6 : det3 (x 5 - x 2) (x 3 - x 2) (x 6 - x 4) =
      -det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 4) := by
    simp only [det3_expand]; ring
  rw [hperm6] at hcr6
  have hf6_0 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have h6_64 : ⟪F.N 6, x 6 - x 4⟫ ≤ 0 := by rw [F.inner_sub]; linarith
  have hmul1 : (-F.f 6 (x 0)) * (det24 x * det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 4)) =
      ⟪F.N 6, x 6 - x 4⟫ * (det24 x * det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2)) := by
    linear_combination -det24 x * hcr6
  have hterm1 : det24 x * det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 4) ≤ 0 := by
    have hle : (-F.f 6 (x 0)) * (det24 x * det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 4)) ≤ 0 := by
      rw [hmul1]; exact mul_nonpos_of_nonpos_of_nonneg h6_64 h235.le
    nlinarith [neg_pos.mpr hf6_0]
  -- Term 2: `det24 x * det3 (x 4 - x 0) (x 6 - x 0) (x 3 - x 2) ≤ 0`
  have hcr4 := s0x_det3_eq F 4 0 4 6 1 3 2 (by decide) (by decide) (by decide)
  have h40 : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1) := by
    have := T.rep 4
    calc x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
      _ = _ := by rw [this]; module
  have h60 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have h10 : x 1 - x 0 = -(x 0 - x 1) := by abel
  have hdet41 : det3 (x 4 - x 0) (x 6 - x 0) (x 1 - x 0) = -oblX2 x 4 * det24 x := by
    rw [h40, h60, h10, det24, vol3_eq_det3]
    simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]
    ring
  rw [hdet41] at hcr4
  have hf4_1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have h4_32 : ⟪F.N 4, x 3 - x 2⟫ ≤ 0 := by rw [F.inner_sub]; linarith
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hd2 : 0 < det24 x * det24 x := mul_self_pos.mpr T.det_ne
  have hmul2 : (-F.f 4 (x 1)) * (det24 x * det3 (x 4 - x 0) (x 6 - x 0) (x 3 - x 2)) =
      ⟪F.N 4, x 3 - x 2⟫ * (oblX2 x 4 * (det24 x * det24 x)) := by
    linear_combination det24 x * hcr4
  have hterm2 : det24 x * det3 (x 4 - x 0) (x 6 - x 0) (x 3 - x 2) ≤ 0 := by
    have hle : (-F.f 4 (x 1)) * (det24 x * det3 (x 4 - x 0) (x 6 - x 0) (x 3 - x 2)) ≤ 0 := by
      rw [hmul2]; exact mul_nonpos_of_nonpos_of_nonneg h4_32 (mul_pos hb4 hd2).le
    nlinarith [neg_pos.mpr hf4_1]
  -- Term 3: `det24 x * det3 (x 3 - x 2) (x 4 - x 2) (x 6 - x 2) < 0`
  have hterm3 := det3_236_x4_neg F
  have hid := congrArg (det24 x * ·) (it_det3_id hx3)
  have hid' : (t - 1) * (det24 x * det3 (x 3 - x 2) (x 4 - x 2) (x 6 - x 2)) =
      t * (det24 x * det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 4)) +
        (s + t - 1) * (det24 x * det3 (x 4 - x 0) (x 6 - x 0) (x 3 - x 2)) := by
    linear_combination -hid
  have hrhs_le : (t - 1) * (det24 x * det3 (x 3 - x 2) (x 4 - x 2) (x 6 - x 2)) ≤ 0 := by
    rw [hid']
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.le hterm1)
      (mul_nonpos_of_nonneg_of_nonpos hu.le hterm2)
  have ht1 : 0 ≤ t - 1 := by
    have : 0 ≤ (t - 1) * (-(det24 x * det3 (x 3 - x 2) (x 4 - x 2) (x 6 - x 2))) := by linarith
    exact nonneg_of_mul_nonneg_left this (neg_pos.mpr hterm3)
  linarith

/-- **(`g2` from `g1`, `g3`, and `strict g1 ∨ strict g3` via `(Iu)` and `(It)`):** -/
theorem t_gt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg13 : F.f 4 (x 3) < F.f 4 (x 2) ∨ F.f 6 (x 6) < F.f 6 (x 4)) :
    1 < t := by
  have T := type24OfFac F
  have hu : 0 < s + t - 1 := u_pos_of_decomp F hs hx3
  have h235 := det3_235_x0x2_pos' F hC hs hx3
  have hcr6 := s0x_det3_eq F 6 2 5 3 0 6 4 (by decide) (by decide) (by decide)
  have hperm6 : det3 (x 5 - x 2) (x 3 - x 2) (x 6 - x 4) =
      -det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 4) := by
    simp only [det3_expand]; ring
  rw [hperm6] at hcr6
  have hf6_0 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have h6_64 : ⟪F.N 6, x 6 - x 4⟫ ≤ 0 := by rw [F.inner_sub]; linarith
  have hmul1 : (-F.f 6 (x 0)) * (det24 x * det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 4)) =
      ⟪F.N 6, x 6 - x 4⟫ * (det24 x * det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2)) := by
    linear_combination -det24 x * hcr6
  have hterm1 : det24 x * det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 4) ≤ 0 := by
    have hle : (-F.f 6 (x 0)) * (det24 x * det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 4)) ≤ 0 := by
      rw [hmul1]; exact mul_nonpos_of_nonpos_of_nonneg h6_64 h235.le
    nlinarith [neg_pos.mpr hf6_0]
  have hcr4 := s0x_det3_eq F 4 0 4 6 1 3 2 (by decide) (by decide) (by decide)
  have h40 : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1) := by
    have := T.rep 4
    calc x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
      _ = _ := by rw [this]; module
  have h60 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have h10 : x 1 - x 0 = -(x 0 - x 1) := by abel
  have hdet41 : det3 (x 4 - x 0) (x 6 - x 0) (x 1 - x 0) = -oblX2 x 4 * det24 x := by
    rw [h40, h60, h10, det24, vol3_eq_det3]
    simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]
    ring
  rw [hdet41] at hcr4
  have hf4_1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have h4_32 : ⟪F.N 4, x 3 - x 2⟫ ≤ 0 := by rw [F.inner_sub]; linarith
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hd2 : 0 < det24 x * det24 x := mul_self_pos.mpr T.det_ne
  have hmul2 : (-F.f 4 (x 1)) * (det24 x * det3 (x 4 - x 0) (x 6 - x 0) (x 3 - x 2)) =
      ⟪F.N 4, x 3 - x 2⟫ * (oblX2 x 4 * (det24 x * det24 x)) := by
    linear_combination det24 x * hcr4
  have hterm2 : det24 x * det3 (x 4 - x 0) (x 6 - x 0) (x 3 - x 2) ≤ 0 := by
    have hle : (-F.f 4 (x 1)) * (det24 x * det3 (x 4 - x 0) (x 6 - x 0) (x 3 - x 2)) ≤ 0 := by
      rw [hmul2]; exact mul_nonpos_of_nonpos_of_nonneg h4_32 (mul_pos hb4 hd2).le
    nlinarith [neg_pos.mpr hf4_1]
  have hterm3 := det3_236_x4_neg F
  have hid := congrArg (det24 x * ·) (it_det3_id hx3)
  have hid' : (t - 1) * (det24 x * det3 (x 3 - x 2) (x 4 - x 2) (x 6 - x 2)) =
      t * (det24 x * det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 4)) +
        (s + t - 1) * (det24 x * det3 (x 4 - x 0) (x 6 - x 0) (x 3 - x 2)) := by
    linear_combination -hid
  have hrhs_lt : (t - 1) * (det24 x * det3 (x 3 - x 2) (x 4 - x 2) (x 6 - x 2)) < 0 := by
    rw [hid']
    rcases hg13 with hg1' | hg3'
    · have h4_lt : ⟪F.N 4, x 3 - x 2⟫ < 0 := by rw [F.inner_sub]; linarith
      have hlt2 : det24 x * det3 (x 4 - x 0) (x 6 - x 0) (x 3 - x 2) < 0 := by
        have hlt : (-F.f 4 (x 1)) * (det24 x * det3 (x 4 - x 0) (x 6 - x 0) (x 3 - x 2)) < 0 := by
          rw [hmul2]; exact mul_neg_of_neg_of_pos h4_lt (mul_pos hb4 hd2)
        exact neg_of_mul_neg_right hlt (neg_pos.mpr hf4_1).le
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ht.le hterm1) (mul_neg_of_pos_of_neg hu hlt2)
    · have h6_lt : ⟪F.N 6, x 6 - x 4⟫ < 0 := by rw [F.inner_sub]; linarith
      have hlt1 : det24 x * det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 4) < 0 := by
        have hlt : (-F.f 6 (x 0)) * (det24 x * det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 4)) < 0 := by
          rw [hmul1]; exact mul_neg_of_neg_of_pos h6_lt h235
        exact neg_of_mul_neg_right hlt (neg_pos.mpr hf6_0).le
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ht hlt1) (mul_nonpos_of_nonneg_of_nonpos hu.le hterm2)
  have ht1 : 0 < t - 1 := by
    have : 0 < (t - 1) * (-(det24 x * det3 (x 3 - x 2) (x 4 - x 2) (x 6 - x 2))) := by linarith
    exact pos_of_mul_pos_left this (neg_pos.mpr hterm3).le
  linarith

/-! ### 4. `g7` (`1 ≤ s` / `1 < s`) via `(Iu)` and `(Is)` (mirror of sec. 3) -/

private theorem u_pos_of_decomp_mirror {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < s + t - 1 := by
  have hdot : ⟪F.N 8, x 3 - x 0⟫ = s * ⟪F.N 8, x 4 - x 0⟫ + t * ⟪F.N 8, x 5 - x 0⟫ := by
    rw [hx3, inner_add_right, inner_smul_right, inner_smul_right]
  rw [F.inner_sub 8 3 0, F.inner_sub 8 4 0, F.inner_sub 8 5 0,
    F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at hdot
  have hIu : (s + t - 1) * (-F.f 8 (x 0)) = t * (-F.f 8 (x 5)) := by
    linear_combination -hdot
  have hf0 : 0 < -F.f 8 (x 0) := neg_pos.mpr (F.neg 8 0 (by decide))
  have hf5 : 0 < -F.f 8 (x 5) := neg_pos.mpr (F.neg 8 5 (by decide))
  have hrhs : 0 < (s + t - 1) * (-F.f 8 (x 0)) := by rw [hIu]; exact mul_pos ht hf5
  exact pos_of_mul_pos_left hrhs hf0.le

private theorem is_det3_id {x : Fin 7 → ℝ³} {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    s * det3 (x 3 - x 6) (x 4 - x 6) (x 2 - x 5) +
      (s + t - 1) * det3 (x 5 - x 0) (x 2 - x 0) (x 3 - x 6) =
      (s - 1) * det3 (x 3 - x 6) (x 5 - x 6) (x 2 - x 6) := by
  have hx4 : s • (x 4 - x 0) = (x 3 - x 0) - t • (x 5 - x 0) := by
    rw [hx3]; abel
  have h46 : s • (x 4 - x 6) = (x 3 - x 0) - t • (x 5 - x 0) + s • (x 0 - x 6) := by
    calc s • (x 4 - x 6) = s • ((x 4 - x 0) + (x 0 - x 6)) := by abel_nf
      _ = s • (x 4 - x 0) + s • (x 0 - x 6) := smul_add _ _ _
      _ = (x 3 - x 0) - t • (x 5 - x 0) + s • (x 0 - x 6) := by rw [hx4]
  have hmul : s * det3 (x 3 - x 6) (x 4 - x 6) (x 2 - x 5) =
      det3 (x 3 - x 6) (s • (x 4 - x 6)) (x 2 - x 5) := by
    simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hmul, h46]
  simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem det3_346_x0x3_neg' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3) < 0 := by
  have h64 : x 6 - x 4 = (x 6 - x 0) - (x 4 - x 0) := by abel
  have h63 : x 6 - x 3 = (x 6 - x 0) - (s • (x 4 - x 0) + t • (x 5 - x 0)) := by
    calc x 6 - x 3 = (x 6 - x 0) - (x 3 - x 0) := by abel
      _ = _ := by rw [hx3]
  have h03 : x 0 - x 3 = -(s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [← hx3]; abel
  have hdet : det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3) =
      -(t * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0)) := by
    rw [h64, h63, h03]
    simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]
    ring
  have h60_pos : 0 < det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    have h10 := det3_AB_x1x0_pos F hC
    have hcr := s0x_det3_eq F 3 0 4 5 1 6 0 (by decide) (by decide) (by decide)
    have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
    have hf60 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
    have h60 : ⟪F.N 3, x 6 - x 0⟫ < 0 := by
      rw [F.inner_sub, F.zero 3 0 (by decide), sub_zero]; exact hf60
    have hmul : (det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0)) * (-F.f 3 (x 1)) =
        (-⟪F.N 3, x 6 - x 0⟫) * (det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 1 - x 0)) := by
      linear_combination det24 x * hcr
    have hrhs : 0 < (-⟪F.N 3, x 6 - x 0⟫) * (det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 1 - x 0)) :=
      mul_pos (neg_pos.mpr h60) h10
    rw [← hmul] at hrhs
    exact pos_of_mul_pos_left hrhs (neg_pos.mpr hf1).le
  rw [hdet]
  have : det24 x * (-(t * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0))) =
      -(t * (det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0))) := by ring
  rw [this, neg_lt_zero]
  exact mul_pos ht h60_pos

private theorem det3_236_x5_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < det24 x * det3 (x 3 - x 6) (x 5 - x 6) (x 2 - x 6) := by
  have T := type24OfFac F
  have hcr := face_det3_eq T.t236 6 3 2 1 5 6 (by decide) (by decide) (by decide)
  have h3 : x 3 - x 6 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
      (oblX6 x 3 - 1) • (x 6 - x 1) := by
    have := T.rep 3
    calc x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
      _ = _ := by rw [this]; module
  have h26 : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  have h16 : x 1 - x 6 = -(x 6 - x 1) := by abel
  have hdet1 : det3 (x 3 - x 6) (x 2 - x 6) (x 1 - x 6) = -oblX0 x 3 * det24 x := by
    rw [h3, h26, h16, det24, vol3_eq_det3]
    simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]
    ring
  have hperm : det3 (x 3 - x 6) (x 2 - x 6) (x 5 - x 6) =
      -det3 (x 3 - x 6) (x 5 - x 6) (x 2 - x 6) := by
    simp only [det3_expand]; ring
  rw [hdet1, hperm] at hcr
  have hN5 : ⟪T.t236.N, x 5 - x 6⟫ = T.t236.f (x 5) := by
    rw [← T.t236.hN, T.t236.zero 6 (by decide), sub_zero]
  rw [hN5] at hcr
  have hf1 : T.t236.f (x 1) < 0 := T.t236.neg 1 (by decide)
  have hf5 : T.t236.f (x 5) < 0 := T.t236.neg 5 (by decide)
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hd2 : 0 < det24 x * det24 x := mul_self_pos.mpr T.det_ne
  have hmul : (-T.t236.f (x 1)) * (det24 x * det3 (x 3 - x 6) (x 5 - x 6) (x 2 - x 6)) =
      (-T.t236.f (x 5)) * oblX0 x 3 * (det24 x * det24 x) := by
    linear_combination -det24 x * hcr
  have hrhs_pos : 0 < (-T.t236.f (x 1)) * (det24 x * det3 (x 3 - x 6) (x 5 - x 6) (x 2 - x 6)) := by
    rw [hmul]; exact mul_pos (mul_pos (neg_pos.mpr hf5) ha3) hd2
  exact pos_of_mul_pos_right hrhs_pos (neg_pos.mpr hf1).le

/-- **(`s ≥ 1` from `g5` and `g6` via `(Iu)` and `(Is)`):** -/
theorem s_ge_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5)) :
    1 ≤ s := by
  have T := type24OfFac F
  have hu : 0 < s + t - 1 := u_pos_of_decomp_mirror F ht hx3
  have h346 := det3_346_x0x3_neg' F hC ht hx3
  -- Term 1: `0 ≤ det24 x * det3 (x 3 - x 6) (x 4 - x 6) (x 2 - x 5)`
  have hcr8 := s0x_det3_eq F 8 3 6 4 0 2 5 (by decide) (by decide) (by decide)
  have hperm8a : det3 (x 6 - x 3) (x 4 - x 3) (x 0 - x 3) =
      det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hperm8b : det3 (x 6 - x 3) (x 4 - x 3) (x 2 - x 5) =
      -det3 (x 3 - x 6) (x 4 - x 6) (x 2 - x 5) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  rw [hperm8a, hperm8b] at hcr8
  have hf8_0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have h8_25 : ⟪F.N 8, x 2 - x 5⟫ ≤ 0 := by rw [F.inner_sub]; linarith
  have hmul1 : (-F.f 8 (x 0)) * (det24 x * det3 (x 3 - x 6) (x 4 - x 6) (x 2 - x 5)) =
      ⟪F.N 8, x 2 - x 5⟫ * (det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3)) := by
    linear_combination -det24 x * hcr8
  have hterm1 : 0 ≤ det24 x * det3 (x 3 - x 6) (x 4 - x 6) (x 2 - x 5) := by
    have hge : 0 ≤ (-F.f 8 (x 0)) * (det24 x * det3 (x 3 - x 6) (x 4 - x 6) (x 2 - x 5)) := by
      rw [hmul1]; exact mul_nonneg_of_nonpos_of_nonpos h8_25 h346.le
    exact nonneg_of_mul_nonneg_right hge (neg_pos.mpr hf8_0)
  -- Term 2: `0 ≤ det24 x * det3 (x 5 - x 0) (x 2 - x 0) (x 3 - x 6)`
  have hcr2 := s0x_det3_eq F 2 0 2 5 1 3 6 (by decide) (by decide) (by decide)
  have h50 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
      oblX6 x 5 • (x 6 - x 1) := by
    have := T.rep 5
    calc x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
      _ = _ := by rw [this]; module
  have h20 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have h10 : x 1 - x 0 = -(x 0 - x 1) := by abel
  have hdet21 : det3 (x 2 - x 0) (x 5 - x 0) (x 1 - x 0) = -oblX6 x 5 * det24 x := by
    rw [h20, h50, h10, det24, vol3_eq_det3]
    simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]
    ring
  have hperm2 : det3 (x 2 - x 0) (x 5 - x 0) (x 3 - x 6) =
      -det3 (x 5 - x 0) (x 2 - x 0) (x 3 - x 6) := by
    simp only [det3_expand]; ring
  rw [hdet21, hperm2] at hcr2
  have hf2_1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have h2_36 : ⟪F.N 2, x 3 - x 6⟫ ≤ 0 := by rw [F.inner_sub]; linarith
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hd2 : 0 < det24 x * det24 x := mul_self_pos.mpr T.det_ne
  have hmul2 : (-F.f 2 (x 1)) * (det24 x * det3 (x 5 - x 0) (x 2 - x 0) (x 3 - x 6)) =
      (-⟪F.N 2, x 3 - x 6⟫) * (oblX6 x 5 * (det24 x * det24 x)) := by
    linear_combination -det24 x * hcr2
  have hterm2 : 0 ≤ det24 x * det3 (x 5 - x 0) (x 2 - x 0) (x 3 - x 6) := by
    have hge : 0 ≤ (-F.f 2 (x 1)) * (det24 x * det3 (x 5 - x 0) (x 2 - x 0) (x 3 - x 6)) := by
      rw [hmul2]; exact mul_nonneg (neg_nonneg.mpr h2_36) (mul_pos hc5 hd2).le
    exact nonneg_of_mul_nonneg_right hge (neg_pos.mpr hf2_1)
  have hterm3 := det3_236_x5_pos F
  have hid := congrArg (det24 x * ·) (is_det3_id hx3)
  have hid' : (s - 1) * (det24 x * det3 (x 3 - x 6) (x 5 - x 6) (x 2 - x 6)) =
      s * (det24 x * det3 (x 3 - x 6) (x 4 - x 6) (x 2 - x 5)) +
        (s + t - 1) * (det24 x * det3 (x 5 - x 0) (x 2 - x 0) (x 3 - x 6)) := by
    linear_combination -hid
  have hrhs_ge : 0 ≤ (s - 1) * (det24 x * det3 (x 3 - x 6) (x 5 - x 6) (x 2 - x 6)) := by
    rw [hid']
    exact add_nonneg (mul_nonneg hs.le hterm1) (mul_nonneg hu.le hterm2)
  have hs1 : 0 ≤ s - 1 := nonneg_of_mul_nonneg_left hrhs_ge hterm3
  linarith

/-- **(`g7` from `g5`, `g6`, and `strict g5 ∨ strict g6` via `(Iu)` and `(Is)`):** -/
theorem s_gt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hg56 : F.f 2 (x 3) < F.f 2 (x 6) ∨ F.f 8 (x 2) < F.f 8 (x 5)) :
    1 < s := by
  have T := type24OfFac F
  have hu : 0 < s + t - 1 := u_pos_of_decomp_mirror F ht hx3
  have h346 := det3_346_x0x3_neg' F hC ht hx3
  have hcr8 := s0x_det3_eq F 8 3 6 4 0 2 5 (by decide) (by decide) (by decide)
  have hperm8a : det3 (x 6 - x 3) (x 4 - x 3) (x 0 - x 3) =
      det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hperm8b : det3 (x 6 - x 3) (x 4 - x 3) (x 2 - x 5) =
      -det3 (x 3 - x 6) (x 4 - x 6) (x 2 - x 5) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  rw [hperm8a, hperm8b] at hcr8
  have hf8_0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have h8_25 : ⟪F.N 8, x 2 - x 5⟫ ≤ 0 := by rw [F.inner_sub]; linarith
  have hmul1 : (-F.f 8 (x 0)) * (det24 x * det3 (x 3 - x 6) (x 4 - x 6) (x 2 - x 5)) =
      ⟪F.N 8, x 2 - x 5⟫ * (det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3)) := by
    linear_combination -det24 x * hcr8
  have hterm1 : 0 ≤ det24 x * det3 (x 3 - x 6) (x 4 - x 6) (x 2 - x 5) := by
    have hge : 0 ≤ (-F.f 8 (x 0)) * (det24 x * det3 (x 3 - x 6) (x 4 - x 6) (x 2 - x 5)) := by
      rw [hmul1]; exact mul_nonneg_of_nonpos_of_nonpos h8_25 h346.le
    exact nonneg_of_mul_nonneg_right hge (neg_pos.mpr hf8_0)
  have hcr2 := s0x_det3_eq F 2 0 2 5 1 3 6 (by decide) (by decide) (by decide)
  have h50 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
      oblX6 x 5 • (x 6 - x 1) := by
    have := T.rep 5
    calc x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
      _ = _ := by rw [this]; module
  have h20 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have h10 : x 1 - x 0 = -(x 0 - x 1) := by abel
  have hdet21 : det3 (x 2 - x 0) (x 5 - x 0) (x 1 - x 0) = -oblX6 x 5 * det24 x := by
    rw [h20, h50, h10, det24, vol3_eq_det3]
    simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]
    ring
  have hperm2 : det3 (x 2 - x 0) (x 5 - x 0) (x 3 - x 6) =
      -det3 (x 5 - x 0) (x 2 - x 0) (x 3 - x 6) := by
    simp only [det3_expand]; ring
  rw [hdet21, hperm2] at hcr2
  have hf2_1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have h2_36 : ⟪F.N 2, x 3 - x 6⟫ ≤ 0 := by rw [F.inner_sub]; linarith
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hd2 : 0 < det24 x * det24 x := mul_self_pos.mpr T.det_ne
  have hmul2 : (-F.f 2 (x 1)) * (det24 x * det3 (x 5 - x 0) (x 2 - x 0) (x 3 - x 6)) =
      (-⟪F.N 2, x 3 - x 6⟫) * (oblX6 x 5 * (det24 x * det24 x)) := by
    linear_combination -det24 x * hcr2
  have hterm2 : 0 ≤ det24 x * det3 (x 5 - x 0) (x 2 - x 0) (x 3 - x 6) := by
    have hge : 0 ≤ (-F.f 2 (x 1)) * (det24 x * det3 (x 5 - x 0) (x 2 - x 0) (x 3 - x 6)) := by
      rw [hmul2]; exact mul_nonneg (neg_nonneg.mpr h2_36) (mul_pos hc5 hd2).le
    exact nonneg_of_mul_nonneg_right hge (neg_pos.mpr hf2_1)
  have hterm3 := det3_236_x5_pos F
  have hid := congrArg (det24 x * ·) (is_det3_id hx3)
  have hid' : (s - 1) * (det24 x * det3 (x 3 - x 6) (x 5 - x 6) (x 2 - x 6)) =
      s * (det24 x * det3 (x 3 - x 6) (x 4 - x 6) (x 2 - x 5)) +
        (s + t - 1) * (det24 x * det3 (x 5 - x 0) (x 2 - x 0) (x 3 - x 6)) := by
    linear_combination -hid
  have hrhs_gt : 0 < (s - 1) * (det24 x * det3 (x 3 - x 6) (x 5 - x 6) (x 2 - x 6)) := by
    rw [hid']
    rcases hg56 with hg5' | hg6'
    · have h2_lt : ⟪F.N 2, x 3 - x 6⟫ < 0 := by rw [F.inner_sub]; linarith
      have hlt2 : 0 < det24 x * det3 (x 5 - x 0) (x 2 - x 0) (x 3 - x 6) := by
        have hgt : 0 < (-F.f 2 (x 1)) * (det24 x * det3 (x 5 - x 0) (x 2 - x 0) (x 3 - x 6)) := by
          rw [hmul2]; exact mul_pos (neg_pos.mpr h2_lt) (mul_pos hc5 hd2)
        exact pos_of_mul_pos_right hgt (neg_pos.mpr hf2_1).le
      exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le hterm1) (mul_pos hu hlt2)
    · have h8_lt : ⟪F.N 8, x 2 - x 5⟫ < 0 := by rw [F.inner_sub]; linarith
      have hlt1 : 0 < det24 x * det3 (x 3 - x 6) (x 4 - x 6) (x 2 - x 5) := by
        have hgt : 0 < (-F.f 8 (x 0)) * (det24 x * det3 (x 3 - x 6) (x 4 - x 6) (x 2 - x 5)) := by
          rw [hmul1]; exact mul_pos_of_neg_of_neg h8_lt h346
        exact pos_of_mul_pos_right hgt (neg_pos.mpr hf8_0).le
      exact add_pos_of_pos_of_nonneg (mul_pos hs hlt1) (mul_nonneg hu.le hterm2)
  have hs1 : 0 < s - 1 := pos_of_mul_pos_left hrhs_gt hterm3.le
  linarith

/-! ### 5. Corollaries `edgeLeaf_L1_of_T` and `edgeLeaf_L2_of_T` -/

/-- **L1 (`04625/25/6+@23-0+`) on the tail region `T` (without `hg0` or `hg2` hypotheses):** -/
theorem edgeLeaf_L1_of_T {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg13 : F.f 4 (x 3) < F.f 4 (x 2) ∨ F.f 6 (x 6) < F.f 6 (x 4))
    (hg36 : F.f 6 (x 6) < F.f 6 (x 4) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (h : ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
      pairG (frameGram x 1 0 2 6) (rowsL1_lex x 1 0 2 6 o l)) :
    IsRupert (univ.image x) :=
  edgeLeaf_L1_of_tail F hC hs ht hx3 (b3_gt_one F hC hg1) hg1 (t_gt_one F hC hs ht hx3 hg1 hg3 hg13) hg3 hg36 h

/-- **L2 (`04625/46/2-@36-0-`) on the tail region `T` (without `hg4` or `hg7` hypotheses):** -/
theorem edgeLeaf_L2_of_T {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hg56 : F.f 2 (x 3) < F.f 2 (x 6) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hg36 : F.f 6 (x 6) < F.f 6 (x 4) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (h : ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
      pairG (frameGram x 1 0 2 6) (rowsL2_lex x 1 0 2 6 o l)) :
    IsRupert (univ.image x) :=
  edgeLeaf_L2_of_tail F hC hs ht hx3 (c3_gt_one F hC hg5) hg5 hg6 (s_gt_one F hC hs ht hx3 hg5 hg6 hg56) hg36 h

end Minimality.T24.TailF2
