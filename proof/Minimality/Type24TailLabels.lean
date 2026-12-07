module

public import Minimality.Type24CoverLeaves
public import Minimality.Type24CoverCell
public import Minimality.Type24EdgeInstLex
public import Minimality.Type24Chamber

/-!
# Type24TailLabels (`OB1-TAIL-ASYM.md`, secs. 0, 2, 3, 5; `OB1-SPIRE-TAIL.md`, sec. 8)

Validity of the two edge-view labels on the spire tail region `T`:
- `L1 = 04625/25/6+@23-0+` (lex view `-(x 3 - x 2) + ε (x 0 - x 2)`)
- `L2 = 04625/46/2-@36-0-` (lex view `-(x 6 - x 3) - ε (x 0 - x 3)`)

Main results:
- `choice22_matrix_id` / `choice22_pairG_id`: the shape-free identity
  `L1 row 1 + L2 row 3 = ‖x 6 - x 2‖²` (OB1-TONGUE / `OB1-TAIL-ASYM.md` sec. 5 choice 22).
- `edgeLeaf_L1_of_tail` / `edgeLeaf_L2_of_tail`: full lex validity of `L1` and `L2` on `T`
  (the predicate consumed by `ob1_frame_cover_lex`), proved from `S0xFac 9 s0x_S24 x`,
  `CbarIn x`, the Lemma-M decomposition `x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)`
  (`0 < s, 0 < t`), `1 < oblX2 x 3` (`g0`), `1 < t` (`g2`), `1 < oblX6 x 3` (`g4`),
  `1 < s` (`g7`), and the four closed core depth hypotheses `g1, g3, g5, g6` (with `g3, g6`
  not both tied simultaneously).
- `tailWit`: explicit rational witness (`M ~ 4.4`, `s = t = 4`) satisfying every hypothesis.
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

namespace Minimality.T24.TailLabels

/-! ### 1. Lex row matrices for `L1` and `L2`, and the choice-22 identity -/

/-- Lex depth rows for `L1 = 04625/25/6+@23-0+`:
level 0 is `rows_04625_25_6p_at23m0p` (`y - x 6` paired with `x 3 - x 2`),
level 1 pairs the same vertex differences with `x 2 - x 0` (`= -(x 0 - x 2)`). -/
noncomputable def rowsL1_lex (x : Fin 7 → ℝ³) (v p q r : Fin 7) :
    Fin 4 → Fin 2 → Fin 3 → Fin 3 → ℝ :=
  let Y := frameY x v p q r
  ![![symOuter (Y 0 - Y 6) (Y 3 - Y 2), symOuter (Y 0 - Y 6) (Y 2 - Y 0)],
    ![symOuter (Y 6 - Y 2) (Y 3 - Y 2), symOuter (Y 6 - Y 2) (Y 2 - Y 0)],
    ![symOuter (Y 4 - Y 6) (Y 3 - Y 2), symOuter (Y 4 - Y 6) (Y 2 - Y 0)],
    ![symOuter (Y 5 - Y 6) (Y 3 - Y 2), symOuter (Y 5 - Y 6) (Y 2 - Y 0)]]

/-- Lex depth rows for `L2 = 04625/46/2-@36-0-`:
level 0 is `rows_04625_46_2m_at36m0m` (`y - x 2` paired with `x 6 - x 3`),
level 1 pairs the same vertex differences with `x 0 - x 3`. -/
noncomputable def rowsL2_lex (x : Fin 7 → ℝ³) (v p q r : Fin 7) :
    Fin 4 → Fin 2 → Fin 3 → Fin 3 → ℝ :=
  let Y := frameY x v p q r
  ![![symOuter (Y 2 - Y 0) (Y 6 - Y 3), symOuter (Y 2 - Y 0) (Y 0 - Y 3)],
    ![symOuter (Y 2 - Y 4) (Y 6 - Y 3), symOuter (Y 2 - Y 4) (Y 0 - Y 3)],
    ![symOuter (Y 2 - Y 5) (Y 6 - Y 3), symOuter (Y 2 - Y 5) (Y 0 - Y 3)],
    ![symOuter (Y 6 - Y 2) (Y 6 - Y 3), symOuter (Y 6 - Y 2) (Y 0 - Y 3)]]

/-- **Shape-free choice-22 identity (matrix form):**
`rowsL1_lex 1 0 + rowsL2_lex 3 0 = symOuter (Y 6 - Y 2) (Y 6 - Y 2)`. -/
theorem choice22_matrix_id (x : Fin 7 → ℝ³) (v p q r : Fin 7) (a b : Fin 3) :
    rowsL1_lex x v p q r 1 0 a b + rowsL2_lex x v p q r 3 0 a b =
      symOuter (frameY x v p q r 6 - frameY x v p q r 2)
        (frameY x v p q r 6 - frameY x v p q r 2) a b := by
  simp only [rowsL1_lex, rowsL2_lex, symOuter, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Shape-free choice-22 identity (metric pairing form):**
`pairG G (L1 row 1, level 0) + pairG G (L2 row 3, level 0) = ‖x 6 - x 2‖²`. -/
theorem choice22_pairG_id (x : Fin 7 → ℝ³) (v p q r : Fin 7)
    (hE : (frameE x v p q r).det ≠ 0) :
    pairG (frameGram x v p q r) (rowsL1_lex x v p q r 1 0) +
      pairG (frameGram x v p q r) (rowsL2_lex x v p q r 3 0) =
      ‖x 6 - x 2‖ ^ 2 := by
  have hL1 : pairG (frameGram x v p q r) (rowsL1_lex x v p q r 1 0) = ⟪x 6 - x 2, x 3 - x 2⟫ := by
    simp only [rowsL1_lex, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [pairG_symOuter _ (frameGram_symm x v p q r), ← inner_frameGram x v p q r hE]
  have hL2 : pairG (frameGram x v p q r) (rowsL2_lex x v p q r 3 0) = ⟪x 6 - x 2, x 6 - x 3⟫ := by
    simp only [rowsL2_lex, Matrix.cons_val, Matrix.cons_val_zero]
    rw [pairG_symOuter _ (frameGram_symm x v p q r), ← inner_frameGram x v p q r hE]
  rw [hL1, hL2, ← inner_add_right]
  have hsum : (x 3 - x 2) + (x 6 - x 3) = x 6 - x 2 := by abel
  rw [hsum, real_inner_self_eq_norm_sq]

/-! ### 2. Generic facet-determinant sign lemma & oblique geometry on `S0xFac` + `CbarIn` -/

section TailGeom

private theorem det3_self_left (u v : ℝ³) : det3 u u v = 0 := by
  simp only [det3_expand]; ring

private theorem det3_self_right (u v : ℝ³) : det3 u v u = 0 := by
  simp only [det3_expand]; ring

private theorem det3_self_mid_right (u v : ℝ³) : det3 u v v = 0 := by
  simp only [det3_expand]; ring

private theorem det3_add_left (a b c d : ℝ³) : det3 (a + b) c d = det3 a c d + det3 b c d := by
  simp only [det3_expand, PiLp.add_apply]; ring

private theorem det3_add_mid (a b c d : ℝ³) : det3 a (b + c) d = det3 a b d + det3 a c d := by
  simp only [det3_expand, PiLp.add_apply]; ring

private theorem det3_add_right (a b c d : ℝ³) : det3 a b (c + d) = det3 a b c + det3 a b d := by
  simp only [det3_expand, PiLp.add_apply]; ring

private theorem det3_sub_left (a b c d : ℝ³) : det3 (a - b) c d = det3 a c d - det3 b c d := by
  simp only [det3_expand, PiLp.sub_apply]; ring

private theorem det3_sub_mid (a b c d : ℝ³) : det3 a (b - c) d = det3 a b d - det3 a c d := by
  simp only [det3_expand, PiLp.sub_apply]; ring

private theorem det3_sub_right (a b c d : ℝ³) : det3 a b (c - d) = det3 a b c - det3 a b d := by
  simp only [det3_expand, PiLp.sub_apply]; ring

private theorem det3_smul_left (s : ℝ) (a b c : ℝ³) : det3 (s • a) b c = s * det3 a b c := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

private theorem det3_smul_mid (s : ℝ) (a b c : ℝ³) : det3 a (s • b) c = s * det3 a b c := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

private theorem det3_smul_right' (s : ℝ) (a b c : ℝ³) : det3 a b (s • c) = s * det3 a b c := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

private theorem det3_neg_left (a b c : ℝ³) : det3 (-a) b c = -det3 a b c := by
  simp only [det3_expand, PiLp.neg_apply]; ring

private theorem det3_neg_right (a b c : ℝ³) : det3 a b (-c) = -det3 a b c := by
  simp only [det3_expand, PiLp.neg_apply]; ring

private theorem det3_cyc (a b c : ℝ³) : det3 a b c = det3 b c a := by
  simp only [det3_expand]; ring

private theorem det3_swap12 (a b c : ℝ³) : det3 a b c = -det3 b a c := by
  simp only [det3_expand]; ring

private theorem det3_swap23 (a b c : ℝ³) : det3 a b c = -det3 a c b := by
  simp only [det3_expand]; ring

/-- 3×3 Cramer identity in `ℝ³`: if `⟪n, v1⟫ = 0` and `⟪n, v2⟫ = 0`, then
`⟪n, u⟫ * det3 v1 v2 w = ⟪n, w⟫ * det3 v1 v2 u`. -/
private theorem inner_det3_cramer (n v1 v2 w u : ℝ³)
    (h1 : ⟪n, v1⟫ = 0) (h2 : ⟪n, v2⟫ = 0) :
    ⟪n, u⟫ * det3 v1 v2 w = ⟪n, w⟫ * det3 v1 v2 u := by
  have hid : ⟪n, u⟫ * det3 v1 v2 w - ⟪n, w⟫ * det3 v1 v2 u =
      ⟪n, v1⟫ * det3 v2 w u - ⟪n, v2⟫ * det3 v1 w u := by
    simp only [det3_expand, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    ring
  rw [h1, h2, zero_mul, zero_mul, sub_self] at hid
  linarith

/-- Facet-determinant identity: for `F : S0xFac 9 s0x_S24 x`, facet `t` containing `j1, j2, j3`,
and any `w, a, b`: `⟪F.N t, x a - x b⟫ * det3 (x j2 - x j1) (x j3 - x j1) (x w - x j1) =
F.f t (x w) * det3 (x j2 - x j1) (x j3 - x j1) (x a - x b)`. -/
private theorem facet_det3_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (t : Fin 9) (j1 j2 j3 w a b : Fin 7)
    (hj1 : j1 ∈ s0x_S24 t) (hj2 : j2 ∈ s0x_S24 t) (hj3 : j3 ∈ s0x_S24 t) :
    ⟪F.N t, x a - x b⟫ * det3 (x j2 - x j1) (x j3 - x j1) (x w - x j1) =
      F.f t (x w) * det3 (x j2 - x j1) (x j3 - x j1) (x a - x b) := by
  have h1 : ⟪F.N t, x j2 - x j1⟫ = 0 := by rw [F.inner_sub, F.zero t j2 hj2, F.zero t j1 hj1, sub_self]
  have h2 : ⟪F.N t, x j3 - x j1⟫ = 0 := by rw [F.inner_sub, F.zero t j3 hj3, F.zero t j1 hj1, sub_self]
  have hcr := inner_det3_cramer (F.N t) (x j2 - x j1) (x j3 - x j1) (x w - x j1) (x a - x b) h1 h2
  rw [F.inner_sub t w j1, F.zero t j1 hj1, sub_zero] at hcr
  exact hcr

private theorem vol3_eq_det3 (a b c : ℝ³) : vol3 a b c = det3 a b c := by
  simp only [vol3, det3_expand]; ring

private theorem frameE_det_eq_det24 (x : Fin 7 → ℝ³) :
    (frameE x 1 0 2 6).det = det24 x := by
  rw [det24, vol3_eq_det3]
  simp only [frameE, det3_expand, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
  ring

/-- In `S0xFac` + `CbarIn`, `oblX2 x 4 * oblX6 x 5 < oblX6 x 4 * oblX2 x 5`. -/
private theorem b4_c5_lt_c4_b5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    oblX2 x 4 * oblX6 x 5 < oblX6 x 4 * oblX2 x 5 := by
  have T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hω4 : 0 < omega4 x := hC.2.1
  have hω5 : 0 < omega5 x := hC.2.2.1
  have eq4 : oblX0 x 4 + oblX6 x 4 - 1 = omega4 x * oblX2 x 4 := by
    have := T.eq4; linarith
  have eq5 : oblX0 x 5 + oblX2 x 5 - 1 = omega5 x * oblX6 x 5 := by
    have := T.eq5; linarith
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

/-- Forced orientation of facet `0345`: `det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2) < 0`. -/
private theorem det3_AB_x0x2_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2) < 0 := by
  have T := type24OfFac F
  have hd_ne : det24 x ≠ 0 := T.det_ne
  have h10 : 0 < det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 1 - x 0) := by
    have h4 : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
        oblX6 x 4 • (x 6 - x 1) := by
      have := T.rep 4
      calc x 4 - x 0 = (x 1 + oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
            oblX6 x 4 • (x 6 - x 1)) - x 0 := by rw [← this]
        _ = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
            oblX6 x 4 • (x 6 - x 1) := by rw [sub_smul, one_smul]; abel
    have h5 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
        oblX6 x 5 • (x 6 - x 1) := by
      have := T.rep 5
      calc x 5 - x 0 = (x 1 + oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
            oblX6 x 5 • (x 6 - x 1)) - x 0 := by rw [← this]
        _ = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
            oblX6 x 5 • (x 6 - x 1) := by rw [sub_smul, one_smul]; abel
    have h1 : x 1 - x 0 = -(x 0 - x 1) := by abel
    rw [h4, h5, h1, det3_neg_right]
    simp only [det3_add_left, det3_add_mid, det3_smul_left, det3_smul_mid, det3_self_left,
      det3_self_right, det3_self_mid_right, mul_zero, zero_mul, neg_zero, add_zero, zero_add]
    have h23 : det3 (x 2 - x 1) (x 6 - x 1) (x 0 - x 1) = det24 x := by
      rw [det24, vol3_eq_det3, det3_cyc, det3_cyc]
    have h32 : det3 (x 6 - x 1) (x 2 - x 1) (x 0 - x 1) = -det24 x := by
      rw [det3_swap12, h23]
    rw [h23, h32]
    have hbc := b4_c5_lt_c4_b5 F hC
    have hd2 : 0 < det24 x ^ 2 := sq_pos_of_ne_zero hd_ne
    nlinarith
  have hcr := facet_det3_eq F 3 0 4 5 1 0 2 (by decide) (by decide) (by decide)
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

/-- Forced orientation of `det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 4)`. -/
private theorem det3_AB_x6x4_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 < det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 4) := by
  have hneg := det3_AB_x0x2_neg F hC
  have hcr := facet_det3_eq F 3 0 4 5 2 6 4 (by decide) (by decide) (by decide)
  have hf2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have hf64 : ⟪F.N 3, x 6 - x 4⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), sub_zero]
    exact F.neg 3 6 (by decide)
  have h20 : det3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 0) =
      -det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2) := by
    have : x 2 - x 0 = -(x 0 - x 2) := by abel
    rw [this, det3_neg_right]
  rw [h20] at hcr
  have hmul : (det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 4)) * (-F.f 3 (x 2)) =
      (-⟪F.N 3, x 6 - x 4⟫) * (-(det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2))) := by
    linear_combination det24 x * hcr
  have hrhs : 0 < (-⟪F.N 3, x 6 - x 4⟫) * (-(det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2))) :=
    mul_pos (neg_pos.mpr hf64) (neg_pos.mpr hneg)
  rw [← hmul] at hrhs
  exact pos_of_mul_pos_left hrhs (by linarith)

/-- Forced orientation of facet `235` against `x 0 - x 2`:
`0 < det24 x * det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2)`. -/
private theorem det3_235_x0x2_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < det24 x * det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2) := by
  have h52 : x 5 - x 2 = (x 5 - x 0) + (x 0 - x 2) := by abel
  have h32 : x 3 - x 2 = s • (x 4 - x 0) + t • (x 5 - x 0) + (x 0 - x 2) := by
    calc x 3 - x 2 = (x 3 - x 0) + (x 0 - x 2) := by abel
      _ = s • (x 4 - x 0) + t • (x 5 - x 0) + (x 0 - x 2) := by rw [hx3]
  have hdet : det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2) =
      -s * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2) := by
    rw [h52, h32]
    simp only [det3_add_left, det3_add_mid, det3_smul_mid, det3_self_mid_right,
      det3_self_left, det3_self_right, mul_zero, add_zero, zero_add]
    rw [det3_swap12 (x 5 - x 0) (x 4 - x 0) (x 0 - x 2)]
    ring
  rw [hdet]
  have hneg := det3_AB_x0x2_neg F hC
  have : det24 x * (-s * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2)) =
      s * (-(det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2))) := by ring
  rw [this]
  exact mul_pos hs (neg_pos.mpr hneg)

/-- Forced orientation of facet `346` against `x 0 - x 3`:
`det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3) < 0`. -/
private theorem det3_346_x0x3_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3) < 0 := by
  have h64 : x 6 - x 4 = (x 6 - x 0) - (x 4 - x 0) := by abel
  have h63 : x 6 - x 3 = (x 6 - x 0) - (s • (x 4 - x 0) + t • (x 5 - x 0)) := by
    calc x 6 - x 3 = (x 6 - x 0) - (x 3 - x 0) := by abel
      _ = (x 6 - x 0) - (s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [hx3]
  have h03 : x 0 - x 3 = -(s • (x 4 - x 0) + t • (x 5 - x 0)) := by
    calc x 0 - x 3 = -(x 3 - x 0) := by abel
      _ = -(s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [hx3]
  have hdet : det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3) =
      -t * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 4) := by
    have hx3' : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
      calc x 3 = (x 3 - x 0) + x 0 := by abel
        _ = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by rw [hx3]; abel
    rw [hx3']
    simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdet]
  have hpos := det3_AB_x6x4_pos F hC
  have : det24 x * (-t * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 4)) =
      -(t * (det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 4))) := by ring
  rw [this]
  exact neg_neg_of_pos (mul_pos ht hpos)

end TailGeom

/-! ### 3. Validity of `L1` and `L2` on the tail region `T` -/

section Labels

/-- **L1 (`04625/25/6+@23-0+`) is valid on the tail region `T`:**
under `S0xFac 9 s0x_S24 x`, `CbarIn x`, the Lemma-M decomposition `x 3 - x 0 = s A + t B`
(`0 < s, t`), `1 < oblX2 x 3` (`g0`), `1 < t` (`g2`), `F.f 4 (x 3) ≤ F.f 4 (x 2)` (`g1`),
`F.f 6 (x 6) ≤ F.f 6 (x 4)` (`g3`), and `F.f 6 (x 6) < F.f 6 (x 4) ∨ F.f 8 (x 2) < F.f 8 (x 5)`
(`g3` and `g6` not both tied simultaneously), the lex leaf predicate of `L1` for
`ob1_frame_cover_lex` proves `IsRupert (univ.image x)`. -/
theorem edgeLeaf_L1_of_tail {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg0 : 1 < oblX2 x 3) (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg2 : 1 < t)
    (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg36 : F.f 6 (x 6) < F.f 6 (x 4) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (h : ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
      pairG (frameGram x 1 0 2 6) (rowsL1_lex x 1 0 2 6 o l)) :
    IsRupert (univ.image x) := by
  let T := type24OfFac F
  have hE : (frameE x 1 0 2 6).det ≠ 0 := by rw [frameE_det_eq_det24]; exact T.det_ne
  have hinj : Function.Injective tfC_edge_04625_25_6p_at23m0p := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hcyc : S0xCycOK s0x_S24 tfC_edge_04625_25_6p_at23m0p tfP_edge_04625_25_6p_at23m0p := by
    decide
  refine Gen.splitAny_isRupert F (EdgeViewLink.inj_of_fac24 F)
    (fun i j hij => ViewGen.s24_sep i j (Ne.symm hij)) ?_
  refine edgeInst_splitAny_lex F 2 3 0 2 (-1) 1 0 (by norm_num)
    tfC_edge_04625_25_6p_at23m0p hinj tfP_edge_04625_25_6p_at23m0p hcyc ?_ 3 2
    (by decide) (by decide) (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1))
    tfD_edge_04625_25_6p_at23m0p tfR_edge_04625_25_6p_at23m0p (by decide) ?_ ?_
  · -- Facets t = 0..8
    intro fac
    fin_cases fac
    · simp [tfP_edge_04625_25_6p_at23m0p]
      exact lexPos3_of_strict (by linarith [show ⟪F.N 0, x 3 - x 2⟫ < 0 from tf_N_neg F 0 (by decide) (by decide)])
    · simp [tfP_edge_04625_25_6p_at23m0p]
      have hf1 : ⟪F.N 1, x 3 - x 2⟫ < 0 := by
        rw [F.inner_sub]
        have e3 := T.eval T.t016 3
        rw [T.t016.zero 0 (by decide), T.t016.zero 1 (by decide), T.t016.zero 6 (by decide)] at e3
        have hn2 : T.t016.f (x 2) < 0 := T.t016.neg 2 (by decide)
        simp only [zero_add, sub_zero, mul_zero, add_zero] at e3
        have hf1_3 : F.f 1 (x 3) = oblX2 x 3 * F.f 1 (x 2) := e3
        have hlt : F.f 1 (x 3) < F.f 1 (x 2) := by nlinarith [show F.f 1 (x 2) < 0 from hn2]
        linarith
      exact lexPos3_of_strict (by linarith)
    · simp [tfP_edge_04625_25_6p_at23m0p]
      exact lexPos3_of_strict (by linarith [show ⟪F.N 2, x 3 - x 2⟫ < 0 from tf_N_neg F 2 (by decide) (by decide)])
    · simp [tfP_edge_04625_25_6p_at23m0p]
      exact lexPos3_of_strict (by linarith [show 0 < ⟪F.N 3, x 3 - x 2⟫ from tf_N_pos F 3 (by decide) (by decide)])
    · simp [tfP_edge_04625_25_6p_at23m0p]
      have h4le : 0 ≤ (-1 : ℝ) * ⟪F.N 4, x 3 - x 2⟫ := by
        rw [F.inner_sub]; linarith
      rcases lt_or_eq_of_le h4le with hlt | heq
      · exact lexPos3_of_strict (by linarith)
      · refine lexPos3_of_tie2 (by linarith) ?_
        rw [F.inner_sub, F.zero 4 0 (by decide), zero_sub, neg_pos]
        exact F.neg 4 2 (by decide)
    · simp [tfP_edge_04625_25_6p_at23m0p]
      exact lexPos3_of_strict (by linarith [show ⟪F.N 5, x 3 - x 2⟫ < 0 from tf_N_neg F 5 (by decide) (by decide)])
    · simp [tfP_edge_04625_25_6p_at23m0p]
      refine lexPos3_of_tie2 ?_ ?_
      · linarith [show ⟪F.N 6, x 3 - x 2⟫ = 0 from tf_N_zero F 6 (by decide) (by decide)]
      · linarith [show ⟪F.N 6, x 0 - x 2⟫ < 0 from tf_N_neg F 6 (by decide) (by decide)]
    · simp [tfP_edge_04625_25_6p_at23m0p]
      refine lexPos3_of_tie2 ?_ ?_
      · linarith [show ⟪F.N 7, x 3 - x 2⟫ = 0 from tf_N_zero F 7 (by decide) (by decide)]
      · linarith [show ⟪F.N 7, x 0 - x 2⟫ < 0 from tf_N_neg F 7 (by decide) (by decide)]
    · simp [tfP_edge_04625_25_6p_at23m0p]
      exact lexPos3_of_strict (by linarith [show 0 < ⟪F.N 8, x 3 - x 2⟫ from tf_N_pos F 8 (by decide) (by decide)])
  · -- Depth rows from `h`
    have hlex : ∀ (o : Fin 4) (u : Fin 7) (dsg_val : ℤ),
        (dsg_val = -1 ∧ rowsL1_lex x 1 0 2 6 o 0 = symOuter (frameY x 1 0 2 6 u - frameY x 1 0 2 6 6) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2) ∧
          rowsL1_lex x 1 0 2 6 o 1 = symOuter (frameY x 1 0 2 6 u - frameY x 1 0 2 6 6) (frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0)) ∨
        (dsg_val = 1 ∧ rowsL1_lex x 1 0 2 6 o 0 = symOuter (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 u) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2) ∧
          rowsL1_lex x 1 0 2 6 o 1 = symOuter (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 u) (frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0)) →
        LexPos3 ((dsg_val : ℝ) * (-1 * ⟪x u - x 6, x 3 - x 2⟫))
                ((dsg_val : ℝ) * (1 * ⟪x u - x 6, x 0 - x 2⟫))
                ((dsg_val : ℝ) * (0 * ⟪x u - x 6, x 2 - x 2⟫)) := by
      intro o u dsg_val hspec
      obtain ⟨l, hl0, hlpos⟩ := h o
      rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
      · dsimp only at hlpos
        rcases hspec with ⟨rfl, h0, _⟩ | ⟨rfl, h0, _⟩
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          exact lexPos3_of_strict (by push_cast; linarith)
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          exact lexPos3_of_strict (by push_cast; linarith [inner_flip x 6 u (x 3 - x 2)])
      · have hz := hl0 0 (by decide)
        dsimp only at hz hlpos
        rcases hspec with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hz
          rw [h1, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          have hflip : ⟪x u - x 6, x 0 - x 2⟫ = -⟪x u - x 6, x 2 - x 0⟫ := by
            rw [← neg_sub (x 2) (x 0), inner_neg_right]
          exact lexPos3_of_tie2 (by push_cast; linarith) (by push_cast; linarith [hflip])
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hz
          rw [h1, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          have hflip : ⟪x u - x 6, x 0 - x 2⟫ = ⟪x 6 - x u, x 2 - x 0⟫ := by
            rw [← neg_sub (x 6) (x u), ← neg_sub (x 2) (x 0), inner_neg_left, inner_neg_right, neg_neg]
          exact lexPos3_of_tie2 (by push_cast; linarith [inner_flip x 6 u (x 3 - x 2)])
            (by push_cast; linarith [hflip])
    intro j hj
    fin_cases j
    · exact hlex 0 0 (-1) (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact hlex 2 4 (-1) (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact absurd rfl hj
    · exact hlex 1 2 1 (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact hlex 3 5 (-1) (Or.inl ⟨rfl, rfl, rfl⟩)
  · -- Rise rows i ≠ 3 (i = 0, 1, 2, 4)
    have h235 := det3_235_x0x2_pos F hC hs hx3
    have hdetE_eq : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
      rw [det24, vol3_eq_det3]
    have hz5 : (0 + 1 : Fin 5) = 1 ∧ (1 + 1 : Fin 5) = 2 ∧ (2 + 1 : Fin 5) = 3 ∧
        (3 + 1 : Fin 5) = 4 ∧ (4 + 1 : Fin 5) = 0 := by decide
    intro i hi
    fin_cases i
    · -- i = 0 (4 - 0, ρ = -1, g2: 1 < t)
      have h52 : x 5 - x 2 = (x 5 - x 0) + (x 0 - x 2) := by abel
      have h32 : x 3 - x 2 = s • (x 4 - x 0) + t • (x 5 - x 0) + (x 0 - x 2) := by
        calc x 3 - x 2 = (x 3 - x 0) + (x 0 - x 2) := by abel
          _ = s • (x 4 - x 0) + t • (x 5 - x 0) + (x 0 - x 2) := by rw [hx3]
      have hdet : det3 (x 4 - x 0) (x 5 - x 2) (x 3 - x 2) =
          (1 - t) * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2) := by
        rw [h52, h32]
        simp only [det3_add_mid, det3_add_right, det3_smul_right', det3_self_left,
          det3_self_right, det3_self_mid_right, mul_zero, add_zero, zero_add]
        rw [det3_swap23 (x 4 - x 0) (x 0 - x 2) (x 5 - x 0)]
        ring
      have hpos : 0 < det24 x * det3 (x 4 - x 0) (x 5 - x 2) (x 3 - x 2) := by
        rw [hdet]
        have : det24 x * ((1 - t) * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2)) =
            (t - 1) * (-(det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2))) := by ring
        rw [this]
        exact mul_pos (sub_pos.mpr hg2) (neg_pos.mpr (det3_AB_x0x2_neg F hC))
      refine lexPos3_of_strict ?_
      simp [tfC_edge_04625_25_6p_at23m0p, tfR_edge_04625_25_6p_at23m0p, hdetE_eq]
      exact hpos
    · -- i = 1 (6 - 4, ρ = -1, g3 + hg36)
      have hcr := facet_det3_eq F 6 2 5 3 0 6 4 (by decide) (by decide) (by decide)
      have hf0 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
      have h64_le : ⟪F.N 6, x 6 - x 4⟫ ≤ 0 := by rw [F.inner_sub]; linarith
      have hperm : det3 (x 5 - x 2) (x 3 - x 2) (x 6 - x 4) =
          det3 (x 6 - x 4) (x 5 - x 2) (x 3 - x 2) := (det3_cyc _ _ _).symm
      rw [hperm] at hcr
      have hmul : (det24 x * det3 (x 6 - x 4) (x 5 - x 2) (x 3 - x 2)) * (-F.f 6 (x 0)) =
          (-⟪F.N 6, x 6 - x 4⟫) * (det24 x * det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2)) := by
        linear_combination det24 x * hcr
      have hge : 0 ≤ det24 x * det3 (x 6 - x 4) (x 5 - x 2) (x 3 - x 2) := by
        have hrhs : 0 ≤ (-⟪F.N 6, x 6 - x 4⟫) * (det24 x * det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2)) :=
          mul_nonneg (by linarith) h235.le
        rw [← hmul] at hrhs
        exact nonneg_of_mul_nonneg_left hrhs (by linarith)
      simp [tfC_edge_04625_25_6p_at23m0p, tfR_edge_04625_25_6p_at23m0p, hdetE_eq]
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact lexPos3_of_strict hlt
      · refine lexPos3_of_tie2 heq.symm ?_
        -- At tie `det3 (x 6 - x 4) (x 5 - x 2) (x 3 - x 2) = 0`, we must have `F.f 6 (x 6) = F.f 6 (x 4)`,
        -- hence `F.f 8 (x 2) < F.f 8 (x 5)` by `hg36`, which forces coord 2 > 0!
        have h64_zero : ⟪F.N 6, x 6 - x 4⟫ = 0 := by
          have hmul0 : (-⟪F.N 6, x 6 - x 4⟫) * (det24 x * det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2)) = 0 := by
            rw [← hmul, ← heq, zero_mul]
          rcases mul_eq_zero.mp hmul0 with h0 | h0
          · linarith
          · exact absurd h0 h235.ne'
        have hf6eq : F.f 6 (x 6) = F.f 6 (x 4) := by rw [F.inner_sub] at h64_zero; linarith
        have hf8lt : F.f 8 (x 2) < F.f 8 (x 5) := by
          rcases hg36 with h | h
          · exact absurd hf6eq h.ne
          · exact h
        -- Express `x 6 - x 4` in the basis `(x 5 - x 2, x 3 - x 2)` using `F.N 6 · (x 6 - x 4) = 0`
        -- Actually we can directly use `inner_det3_cramer`? No, we need the coefficient on `x 3 - x 2`:
        -- Use `F.N 7` and `F.N 8`! Since `det3 (x 6 - x 4) (x 5 - x 2) (x 3 - x 2) = 0` and
        -- `det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2) ≠ 0`, `x 5 - x 2` and `x 3 - x 2` are linearly independent,
        -- or even simpler: use the 3×3 determinant identity with `F.N 7` and `F.N 8`!
        -- Let `u = x 6 - x 4`, `v1 = x 5 - x 2`, `v2 = x 3 - x 2`, `w = x 0 - x 2`.
        -- For ANY `n1, n2 : ℝ³`, `det3 u v1 w * (⟪n1, v1⟫ * ⟪n2, v2⟫ - ⟪n1, v2⟫ * ⟪n2, v1⟫) = ...`
        have hlin : det3 (x 6 - x 4) (x 5 - x 2) (x 0 - x 2) *
              (⟪F.N 7, x 5 - x 2⟫ * ⟪F.N 8, x 3 - x 2⟫ - ⟪F.N 7, x 3 - x 2⟫ * ⟪F.N 8, x 5 - x 2⟫) =
            (⟪F.N 7, x 6 - x 4⟫ * ⟪F.N 8, x 5 - x 2⟫ - ⟪F.N 8, x 6 - x 4⟫ * ⟪F.N 7, x 5 - x 2⟫) *
              det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2) +
            ⟪F.N 7, x 5 - x 2⟫ * (⟪F.N 8, x 0 - x 2⟫ * det3 (x 6 - x 4) (x 5 - x 2) (x 3 - x 2)) -
            ⟪F.N 8, x 5 - x 2⟫ * (⟪F.N 7, x 0 - x 2⟫ * det3 (x 6 - x 4) (x 5 - x 2) (x 3 - x 2)) := by
          simp only [det3_expand, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
          ring
        have hdet0 : det3 (x 6 - x 4) (x 5 - x 2) (x 3 - x 2) = 0 := by
          rcases mul_eq_zero.mp heq.symm with h0 | h0
          · exact absurd h0 T.det_ne
          · exact h0
        have h7_32 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
          rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_self]
        have h8_64 : ⟪F.N 8, x 6 - x 4⟫ = 0 := by
          rw [F.inner_sub, F.zero 8 6 (by decide), F.zero 8 4 (by decide), sub_self]
        have h7_52 : ⟪F.N 7, x 5 - x 2⟫ < 0 := by
          rw [F.inner_sub, F.zero 7 2 (by decide), sub_zero]; exact F.neg 7 5 (by decide)
        have h8_32 : 0 < ⟪F.N 8, x 3 - x 2⟫ := by
          rw [F.inner_sub, F.zero 8 3 (by decide), zero_sub, neg_pos]; exact F.neg 8 2 (by decide)
        have h7_64 : 0 < ⟪F.N 7, x 6 - x 4⟫ := by
          rw [F.inner_sub, F.zero 7 6 (by decide), zero_sub, neg_pos]; exact F.neg 7 4 (by decide)
        have h8_52 : 0 < ⟪F.N 8, x 5 - x 2⟫ := by rw [F.inner_sub]; linarith
        simp only [hdet0, h7_32, h8_64, mul_zero, zero_mul, sub_zero, zero_sub] at hlin
        have hden : ⟪F.N 7, x 5 - x 2⟫ * ⟪F.N 8, x 3 - x 2⟫ < 0 := mul_neg_of_neg_of_pos h7_52 h8_32
        have hnum : 0 < ⟪F.N 7, x 6 - x 4⟫ * ⟪F.N 8, x 5 - x 2⟫ := mul_pos h7_64 h8_52
        have hmul_pos : (-(det24 x * det3 (x 6 - x 4) (x 5 - x 2) (x 0 - x 2))) *
            (-(⟪F.N 7, x 5 - x 2⟫ * ⟪F.N 8, x 3 - x 2⟫)) =
            (⟪F.N 7, x 6 - x 4⟫ * ⟪F.N 8, x 5 - x 2⟫) *
              (det24 x * det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2)) := by
          linear_combination det24 x * hlin
        have hrhs : 0 < (⟪F.N 7, x 6 - x 4⟫ * ⟪F.N 8, x 5 - x 2⟫) *
            (det24 x * det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2)) := mul_pos hnum h235
        rw [← hmul_pos] at hrhs
        have hres := pos_of_mul_pos_left hrhs (by linarith)
        exact hres
    · -- i = 2 (2 - 6, ρ = 1, FORCED by facet 6 = 235)
      have hcr := facet_det3_eq F 6 2 5 3 0 2 6 (by decide) (by decide) (by decide)
      have hf0 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
      have h26 : 0 < ⟪F.N 6, x 2 - x 6⟫ := by
        rw [F.inner_sub, F.zero 6 2 (by decide), zero_sub, neg_pos]; exact F.neg 6 6 (by decide)
      have hperm : det3 (x 5 - x 2) (x 3 - x 2) (x 2 - x 6) =
          det3 (x 2 - x 6) (x 5 - x 2) (x 3 - x 2) := (det3_cyc _ _ _).symm
      rw [hperm] at hcr
      have hmul : (det24 x * det3 (x 2 - x 6) (x 5 - x 2) (x 3 - x 2)) * (-F.f 6 (x 0)) =
          -(⟪F.N 6, x 2 - x 6⟫ * (det24 x * det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2))) := by
        linear_combination det24 x * hcr
      have hrhs : -(⟪F.N 6, x 2 - x 6⟫ * (det24 x * det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2))) < 0 := by
        linarith [mul_pos h26 h235]
      rw [← hmul] at hrhs
      have hneg := neg_of_mul_neg_left hrhs (by linarith)
      refine lexPos3_of_strict ?_
      simp [tfC_edge_04625_25_6p_at23m0p, tfR_edge_04625_25_6p_at23m0p, hdetE_eq]
      exact hneg
    · exact absurd rfl hi
    · -- i = 4 (0 - 5, ρ = -1, FORCED by facet 6 = 235)
      have hcr := facet_det3_eq F 6 2 5 3 0 0 5 (by decide) (by decide) (by decide)
      have hf0 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
      have h05 : ⟪F.N 6, x 0 - x 5⟫ < 0 := by
        rw [F.inner_sub, F.zero 6 5 (by decide), sub_zero]; exact hf0
      have hperm : det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 5) =
          det3 (x 0 - x 5) (x 5 - x 2) (x 3 - x 2) := (det3_cyc _ _ _).symm
      rw [hperm] at hcr
      have hmul : (det24 x * det3 (x 0 - x 5) (x 5 - x 2) (x 3 - x 2)) * (-F.f 6 (x 0)) =
          (-⟪F.N 6, x 0 - x 5⟫) * (det24 x * det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2)) := by
        linear_combination det24 x * hcr
      have hrhs : 0 < (-⟪F.N 6, x 0 - x 5⟫) * (det24 x * det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2)) :=
        mul_pos (neg_pos.mpr h05) h235
      rw [← hmul] at hrhs
      have hpos := pos_of_mul_pos_left hrhs (by linarith)
      refine lexPos3_of_strict ?_
      simp [tfC_edge_04625_25_6p_at23m0p, tfR_edge_04625_25_6p_at23m0p, hdetE_eq]
      exact hpos

/-- **L2 (`04625/46/2-@36-0-`) is valid on the tail region `T`:**
under `S0xFac 9 s0x_S24 x`, `CbarIn x`, the Lemma-M decomposition `x 3 - x 0 = s A + t B`
(`0 < s, t`), `1 < oblX6 x 3` (`g4`), `1 < s` (`g7`), `F.f 2 (x 3) ≤ F.f 2 (x 6)` (`g5`),
`F.f 8 (x 2) ≤ F.f 8 (x 5)` (`g6`), and `F.f 6 (x 6) < F.f 6 (x 4) ∨ F.f 8 (x 2) < F.f 8 (x 5)`
(`g3` and `g6` not both tied simultaneously), the lex leaf predicate of `L2` for
`ob1_frame_cover_lex` proves `IsRupert (univ.image x)`. -/
theorem edgeLeaf_L2_of_tail {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg4 : 1 < oblX6 x 3) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5)) (hg7 : 1 < s)
    (hg36 : F.f 6 (x 6) < F.f 6 (x 4) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (h : ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
      pairG (frameGram x 1 0 2 6) (rowsL2_lex x 1 0 2 6 o l)) :
    IsRupert (univ.image x) := by
  let T := type24OfFac F
  have hE : (frameE x 1 0 2 6).det ≠ 0 := by rw [frameE_det_eq_det24]; exact T.det_ne
  have hinj : Function.Injective tfC_edge_04625_46_2m_at36m0m := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hcyc : S0xCycOK s0x_S24 tfC_edge_04625_46_2m_at36m0m tfP_edge_04625_46_2m_at36m0m := by
    decide
  refine Gen.splitAny_isRupert F (EdgeViewLink.inj_of_fac24 F)
    (fun i j hij => ViewGen.s24_sep i j (Ne.symm hij)) ?_
  refine edgeInst_splitAny_lex F 3 6 0 3 (-1) (-1) 0 (by norm_num)
    tfC_edge_04625_46_2m_at36m0m hinj tfP_edge_04625_46_2m_at36m0m hcyc ?_ 1 3
    (by decide) (by decide) ((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1))
    tfD_edge_04625_46_2m_at36m0m tfR_edge_04625_46_2m_at36m0m (by decide) ?_ ?_
  · -- Facets t = 0..8
    intro fac
    fin_cases fac
    · simp [tfP_edge_04625_46_2m_at36m0m]
      have hf0 : 0 < ⟪F.N 0, x 6 - x 3⟫ := by
        rw [F.inner_sub]
        have e3 := T.eval T.t012 3
        rw [T.t012.zero 0 (by decide), T.t012.zero 1 (by decide), T.t012.zero 2 (by decide)] at e3
        have hn6 : T.t012.f (x 6) < 0 := T.t012.neg 6 (by decide)
        simp only [zero_add, sub_zero, mul_zero, add_zero] at e3
        have hf0_3 : F.f 0 (x 3) = oblX6 x 3 * F.f 0 (x 6) := e3
        have hlt : F.f 0 (x 3) < F.f 0 (x 6) := by nlinarith [show F.f 0 (x 6) < 0 from hn6]
        linarith
      exact lexPos3_of_strict (by linarith)
    · simp [tfP_edge_04625_46_2m_at36m0m]
      exact lexPos3_of_strict (by linarith [show 0 < ⟪F.N 1, x 6 - x 3⟫ from tf_N_pos F 1 (by decide) (by decide)])
    · simp [tfP_edge_04625_46_2m_at36m0m]
      have h2le : 0 ≤ -((-1 : ℝ) * ⟪F.N 2, x 6 - x 3⟫) := by
        rw [F.inner_sub]; linarith
      rcases lt_or_eq_of_le h2le with hlt | heq
      · exact lexPos3_of_strict (by linarith)
      · refine lexPos3_of_tie2 (by linarith) ?_
        linarith [F.inner_sub 2 0 3, F.zero 2 0 (by decide), F.neg 2 3 (by decide)]
    · simp [tfP_edge_04625_46_2m_at36m0m]
      exact lexPos3_of_strict (by linarith [show ⟪F.N 3, x 6 - x 3⟫ < 0 from tf_N_neg F 3 (by decide) (by decide)])
    · simp [tfP_edge_04625_46_2m_at36m0m]
      exact lexPos3_of_strict (by linarith [show 0 < ⟪F.N 4, x 6 - x 3⟫ from tf_N_pos F 4 (by decide) (by decide)])
    · simp [tfP_edge_04625_46_2m_at36m0m]
      exact lexPos3_of_strict (by linarith [show 0 < ⟪F.N 5, x 6 - x 3⟫ from tf_N_pos F 5 (by decide) (by decide)])
    · simp [tfP_edge_04625_46_2m_at36m0m]
      exact lexPos3_of_strict (by linarith [show ⟪F.N 6, x 6 - x 3⟫ < 0 from tf_N_neg F 6 (by decide) (by decide)])
    · simp [tfP_edge_04625_46_2m_at36m0m]
      refine lexPos3_of_tie2 ?_ ?_
      · linarith [show ⟪F.N 7, x 6 - x 3⟫ = 0 from tf_N_zero F 7 (by decide) (by decide)]
      · linarith [show ⟪F.N 7, x 0 - x 3⟫ < 0 from tf_N_neg F 7 (by decide) (by decide)]
    · simp [tfP_edge_04625_46_2m_at36m0m]
      refine lexPos3_of_tie2 ?_ ?_
      · linarith [show ⟪F.N 8, x 6 - x 3⟫ = 0 from tf_N_zero F 8 (by decide) (by decide)]
      · linarith [show ⟪F.N 8, x 0 - x 3⟫ < 0 from tf_N_neg F 8 (by decide) (by decide)]
  · -- Depth rows from `h`
    have hlex : ∀ (o : Fin 4) (u : Fin 7) (dsg_val : ℤ),
        (dsg_val = 1 ∧ rowsL2_lex x 1 0 2 6 o 0 = symOuter (frameY x 1 0 2 6 2 - frameY x 1 0 2 6 u) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3) ∧
          rowsL2_lex x 1 0 2 6 o 1 = symOuter (frameY x 1 0 2 6 2 - frameY x 1 0 2 6 u) (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 3)) ∨
        (dsg_val = -1 ∧ rowsL2_lex x 1 0 2 6 o 0 = symOuter (frameY x 1 0 2 6 u - frameY x 1 0 2 6 2) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3) ∧
          rowsL2_lex x 1 0 2 6 o 1 = symOuter (frameY x 1 0 2 6 u - frameY x 1 0 2 6 2) (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 3)) →
        LexPos3 ((dsg_val : ℝ) * (-1 * ⟪x u - x 2, x 6 - x 3⟫))
                ((dsg_val : ℝ) * (-1 * ⟪x u - x 2, x 0 - x 3⟫))
                ((dsg_val : ℝ) * (0 * ⟪x u - x 2, x 3 - x 3⟫)) := by
      intro o u dsg_val hspec
      obtain ⟨l, hl0, hlpos⟩ := h o
      rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
      · dsimp only at hlpos
        rcases hspec with ⟨rfl, h0, _⟩ | ⟨rfl, h0, _⟩
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          exact lexPos3_of_strict (by push_cast; linarith [inner_flip x u 2 (x 6 - x 3)])
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          exact lexPos3_of_strict (by push_cast; linarith)
      · have hz := hl0 0 (by decide)
        dsimp only at hz hlpos
        rcases hspec with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hz
          rw [h1, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          exact lexPos3_of_tie2 (by push_cast; linarith [inner_flip x u 2 (x 6 - x 3)])
            (by push_cast; linarith [inner_flip x u 2 (x 0 - x 3)])
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hz
          rw [h1, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          exact lexPos3_of_tie2 (by push_cast; linarith) (by push_cast; linarith)
    intro j hj
    fin_cases j
    · exact hlex 0 0 1 (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact hlex 1 4 1 (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact hlex 3 6 (-1) (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact absurd rfl hj
    · exact hlex 2 5 1 (Or.inl ⟨rfl, rfl, rfl⟩)
  · -- Rise rows i ≠ 1 (i = 0, 2, 3, 4)
    have h346 := det3_346_x0x3_neg F hC ht hx3
    have hdetE_eq : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
      rw [det24, vol3_eq_det3]
    have hz5 : (0 + 1 : Fin 5) = 1 ∧ (1 + 1 : Fin 5) = 2 ∧ (2 + 1 : Fin 5) = 3 ∧
        (3 + 1 : Fin 5) = 4 ∧ (4 + 1 : Fin 5) = 0 := by decide
    intro i hi
    fin_cases i
    · -- i = 0 (4 - 0, ρ = 1, FORCED by facet 8 = 346)
      have hcr := facet_det3_eq F 8 3 6 4 0 4 0 (by decide) (by decide) (by decide)
      have hf0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
      have h40 : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
        rw [F.inner_sub, F.zero 8 4 (by decide), zero_sub, neg_pos]; exact hf0
      have hperm1 : det3 (x 6 - x 3) (x 4 - x 3) (x 0 - x 3) =
          det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3) := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      have hperm2 : det3 (x 6 - x 3) (x 4 - x 3) (x 4 - x 0) =
          det3 (x 4 - x 0) (x 6 - x 4) (x 6 - x 3) := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      rw [hperm1, hperm2] at hcr
      have hmul : (det24 x * det3 (x 4 - x 0) (x 6 - x 4) (x 6 - x 3)) * (-F.f 8 (x 0)) =
          ⟪F.N 8, x 4 - x 0⟫ * (-(det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3))) := by
        linear_combination det24 x * hcr
      have hrhs : 0 < ⟪F.N 8, x 4 - x 0⟫ * (-(det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3))) :=
        mul_pos h40 (neg_pos.mpr h346)
      rw [← hmul] at hrhs
      have hpos := pos_of_mul_pos_left hrhs (by linarith)
      refine lexPos3_of_strict ?_
      simp [tfC_edge_04625_46_2m_at36m0m, tfR_edge_04625_46_2m_at36m0m, hdetE_eq]
      exact hpos
    · exact absurd rfl hi
    · -- i = 2 (2 - 6, ρ = -1, FORCED by facet 8 = 346)
      have hcr := facet_det3_eq F 8 3 6 4 0 2 6 (by decide) (by decide) (by decide)
      have hf0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
      have h26 : ⟪F.N 8, x 2 - x 6⟫ < 0 := by
        rw [F.inner_sub, F.zero 8 6 (by decide), sub_zero]; exact F.neg 8 2 (by decide)
      have hperm1 : det3 (x 6 - x 3) (x 4 - x 3) (x 0 - x 3) =
          det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3) := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      have hperm2 : det3 (x 6 - x 3) (x 4 - x 3) (x 2 - x 6) =
          det3 (x 2 - x 6) (x 6 - x 4) (x 6 - x 3) := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      rw [hperm1, hperm2] at hcr
      have hmul : (det24 x * det3 (x 2 - x 6) (x 6 - x 4) (x 6 - x 3)) * (-F.f 8 (x 0)) =
          (-⟪F.N 8, x 2 - x 6⟫) * (det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3)) := by
        linear_combination det24 x * hcr
      have hrhs : (-⟪F.N 8, x 2 - x 6⟫) * (det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3)) < 0 :=
        mul_neg_of_pos_of_neg (neg_pos.mpr h26) h346
      rw [← hmul] at hrhs
      have hneg := neg_of_mul_neg_left hrhs (by linarith)
      refine lexPos3_of_strict ?_
      simp [tfC_edge_04625_46_2m_at36m0m, tfR_edge_04625_46_2m_at36m0m, hdetE_eq]
      exact hneg
    · -- i = 3 (5 - 2, ρ = 1, g6 + hg36)
      have hcr := facet_det3_eq F 8 3 6 4 0 5 2 (by decide) (by decide) (by decide)
      have hf0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
      have h52 : 0 ≤ ⟪F.N 8, x 5 - x 2⟫ := by rw [F.inner_sub]; linarith
      have hperm1 : det3 (x 6 - x 3) (x 4 - x 3) (x 0 - x 3) =
          det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3) := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      have hperm2 : det3 (x 6 - x 3) (x 4 - x 3) (x 5 - x 2) =
          det3 (x 5 - x 2) (x 6 - x 4) (x 6 - x 3) := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      rw [hperm1, hperm2] at hcr
      have hmul : (det24 x * det3 (x 5 - x 2) (x 6 - x 4) (x 6 - x 3)) * (-F.f 8 (x 0)) =
          ⟪F.N 8, x 5 - x 2⟫ * (-(det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3))) := by
        linear_combination det24 x * hcr
      have hge : 0 ≤ det24 x * det3 (x 5 - x 2) (x 6 - x 4) (x 6 - x 3) := by
        have hrhs : 0 ≤ ⟪F.N 8, x 5 - x 2⟫ * (-(det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3))) :=
          mul_nonneg h52 (neg_pos.mpr h346).le
        rw [← hmul] at hrhs
        exact nonneg_of_mul_nonneg_left hrhs (by linarith)
      simp [tfC_edge_04625_46_2m_at36m0m, tfR_edge_04625_46_2m_at36m0m, hdetE_eq]
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact lexPos3_of_strict hlt
      · refine lexPos3_of_tie2 heq.symm ?_
        have h52_zero : ⟪F.N 8, x 5 - x 2⟫ = 0 := by
          have hmul0 : ⟪F.N 8, x 5 - x 2⟫ * (-(det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3))) = 0 := by
            rw [← hmul, ← heq, zero_mul]
          rcases mul_eq_zero.mp hmul0 with h0 | h0
          · exact h0
          · exact absurd (by linarith : det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3) = 0) h346.ne
        have hf8eq : F.f 8 (x 5) = F.f 8 (x 2) := by rw [F.inner_sub] at h52_zero; linarith
        have hf6lt : F.f 6 (x 6) < F.f 6 (x 4) := by
          rcases hg36 with h | h
          · exact h
          · exact absurd hf8eq.symm h.ne
        have hlin : det3 (x 5 - x 2) (x 6 - x 4) (x 0 - x 3) *
              (⟪F.N 6, x 6 - x 4⟫ * ⟪F.N 7, x 6 - x 3⟫ - ⟪F.N 6, x 6 - x 3⟫ * ⟪F.N 7, x 6 - x 4⟫) =
            (⟪F.N 6, x 5 - x 2⟫ * ⟪F.N 7, x 6 - x 4⟫ - ⟪F.N 7, x 5 - x 2⟫ * ⟪F.N 6, x 6 - x 4⟫) *
              det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3) +
            ⟪F.N 6, x 6 - x 4⟫ * (⟪F.N 7, x 0 - x 3⟫ * det3 (x 5 - x 2) (x 6 - x 4) (x 6 - x 3)) -
            ⟪F.N 7, x 6 - x 4⟫ * (⟪F.N 6, x 0 - x 3⟫ * det3 (x 5 - x 2) (x 6 - x 4) (x 6 - x 3)) := by
          simp only [det3_expand, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
          ring
        have hdet0 : det3 (x 5 - x 2) (x 6 - x 4) (x 6 - x 3) = 0 := by
          rcases mul_eq_zero.mp heq.symm with h0 | h0
          · exact absurd h0 T.det_ne
          · exact h0
        have h7_63 : ⟪F.N 7, x 6 - x 3⟫ = 0 := by
          rw [F.inner_sub, F.zero 7 6 (by decide), F.zero 7 3 (by decide), sub_self]
        have h6_52 : ⟪F.N 6, x 5 - x 2⟫ = 0 := by
          rw [F.inner_sub, F.zero 6 5 (by decide), F.zero 6 2 (by decide), sub_self]
        have h6_64 : ⟪F.N 6, x 6 - x 4⟫ < 0 := by rw [F.inner_sub]; linarith
        have h7_64 : 0 < ⟪F.N 7, x 6 - x 4⟫ := by
          rw [F.inner_sub, F.zero 7 6 (by decide), zero_sub, neg_pos]; exact F.neg 7 4 (by decide)
        have h7_52 : ⟪F.N 7, x 5 - x 2⟫ < 0 := by
          rw [F.inner_sub, F.zero 7 2 (by decide), sub_zero]; exact F.neg 7 5 (by decide)
        have h6_63 : ⟪F.N 6, x 6 - x 3⟫ < 0 := by
          rw [F.inner_sub, F.zero 6 3 (by decide), sub_zero]; exact F.neg 6 6 (by decide)
        simp only [hdet0, h7_63, h6_52, mul_zero, zero_mul, sub_zero, zero_sub] at hlin
        have hden : ⟪F.N 6, x 6 - x 3⟫ * ⟪F.N 7, x 6 - x 4⟫ < 0 := mul_neg_of_neg_of_pos h6_63 h7_64
        have hnum : 0 < ⟪F.N 7, x 5 - x 2⟫ * ⟪F.N 6, x 6 - x 4⟫ := mul_pos_of_neg_of_neg h7_52 h6_64
        have hmul_pos : (det24 x * det3 (x 5 - x 2) (x 6 - x 4) (x 0 - x 3)) *
            (-(⟪F.N 6, x 6 - x 3⟫ * ⟪F.N 7, x 6 - x 4⟫)) =
            (⟪F.N 7, x 5 - x 2⟫ * ⟪F.N 6, x 6 - x 4⟫) *
              (-(det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3))) := by
          linear_combination det24 x * hlin
        have hrhs : 0 < (⟪F.N 7, x 5 - x 2⟫ * ⟪F.N 6, x 6 - x 4⟫) *
            (-(det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3))) :=
          mul_pos hnum (neg_pos.mpr h346)
        rw [← hmul_pos] at hrhs
        have hres := pos_of_mul_pos_left hrhs (by linarith)
        exact hres
    · -- i = 4 (0 - 5, ρ = 1, g7: 1 < s)
      have hdet : det3 (x 0 - x 5) (x 6 - x 4) (x 6 - x 3) =
          (s - 1) * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 4) := by
        have hx3' : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
          calc x 3 = (x 3 - x 0) + x 0 := by abel
            _ = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by rw [hx3]; abel
        rw [hx3']
        simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hpos : 0 < det24 x * det3 (x 0 - x 5) (x 6 - x 4) (x 6 - x 3) := by
        rw [hdet]
        have : det24 x * ((s - 1) * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 4)) =
            (s - 1) * (det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 4)) := by ring
        rw [this]
        exact mul_pos (sub_pos.mpr hg7) (det3_AB_x6x4_pos F hC)
      refine lexPos3_of_strict ?_
      simp [tfC_edge_04625_46_2m_at36m0m, tfR_edge_04625_46_2m_at36m0m, hdetE_eq]
      exact hpos

end Labels

/-! ### 4. Satisfiability: explicit rational tail witness (`M = 22/5`, `s = t = 4`) -/

section Sat

noncomputable def tailWitX : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 0, 0], !₂[0, 1, 0], !₂[9/5, 18/5, 22/5],
    !₂[11/10, 1/10, 1], !₂[11/10, 4/5, 1/10], !₂[0, 0, 1]]

noncomputable def tailWitN : Fin 9 → ℝ³ :=
  ![!₂[0, 0, -1],
    !₂[0, -1, 0],
    !₂[1, 1, -9],
    !₂[79, -9, -7],
    !₂[1, -11, 1],
    !₂[-1, 0, 0],
    !₂[57, 233, -161],
    !₂[-35, 9, 9],
    !₂[17, -187, 189]]

noncomputable def tailWitC : Fin 9 → ℝ :=
  ![0, 0, 1, 79, 1, 0, 233, 9, 189]

noncomputable def tailWitF : S0xFac 9 s0x_S24 tailWitX where
  f t y := ⟪tailWitN t, y⟫ - tailWitC t
  N := tailWitN
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;>
      first | (exfalso; revert hi; decide) |
        (simp [tailWitX, tailWitN, tailWitC, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)
  neg t i hi := by
    fin_cases t <;> fin_cases i <;>
      first | (exfalso; revert hi; decide) |
        (simp [tailWitX, tailWitN, tailWitC, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)

theorem tailWit_sat :
    CbarIn tailWitX ∧
    tailWitX 3 - tailWitX 0 = (4 : ℝ) • (tailWitX 4 - tailWitX 0) + (4 : ℝ) • (tailWitX 5 - tailWitX 0) ∧
    1 < oblX2 tailWitX 3 ∧
    tailWitF.f 4 (tailWitX 3) ≤ tailWitF.f 4 (tailWitX 2) ∧
    tailWitF.f 6 (tailWitX 6) ≤ tailWitF.f 6 (tailWitX 4) ∧
    1 < oblX6 tailWitX 3 ∧
    tailWitF.f 2 (tailWitX 3) ≤ tailWitF.f 2 (tailWitX 6) ∧
    tailWitF.f 8 (tailWitX 2) ≤ tailWitF.f 8 (tailWitX 5) ∧
    (tailWitF.f 6 (tailWitX 6) < tailWitF.f 6 (tailWitX 4) ∨
      tailWitF.f 8 (tailWitX 2) < tailWitF.f 8 (tailWitX 5)) := by
  have hdet : det24 tailWitX = 1 := by
    rw [det24, vol3_eq_det3]
    norm_num [det3_expand, tailWitX]
  have hX0_3 : oblX0 tailWitX 3 = 9 / 5 := by
    rw [oblX0, hdet]; simp [vol3_eq_det3, det3_expand, tailWitX]
  have hX2_3 : oblX2 tailWitX 3 = 18 / 5 := by
    rw [oblX2, hdet]; simp [vol3_eq_det3, det3_expand, tailWitX]
  have hX6_3 : oblX6 tailWitX 3 = 22 / 5 := by
    rw [oblX6, hdet]; simp [vol3_eq_det3, det3_expand, tailWitX]
  have hX0_4 : oblX0 tailWitX 4 = 11 / 10 := by
    rw [oblX0, hdet]; simp [vol3_eq_det3, det3_expand, tailWitX]
  have hX2_4 : oblX2 tailWitX 4 = 1 / 10 := by
    rw [oblX2, hdet]; simp [vol3_eq_det3, det3_expand, tailWitX]
  have hX6_4 : oblX6 tailWitX 4 = 1 := by
    rw [oblX6, hdet]; simp [vol3_eq_det3, det3_expand, tailWitX]
  have hX0_5 : oblX0 tailWitX 5 = 11 / 10 := by
    rw [oblX0, hdet]; simp [vol3_eq_det3, det3_expand, tailWitX]
  have hX2_5 : oblX2 tailWitX 5 = 4 / 5 := by
    rw [oblX2, hdet]; simp [vol3_eq_det3, det3_expand, tailWitX]
  have hX6_5 : oblX6 tailWitX 5 = 1 / 10 := by
    rw [oblX6, hdet]; simp [vol3_eq_det3, det3_expand, tailWitX]
  have hω3 : omega3 tailWitX = 35 / 9 := by
    rw [omega3, hX0_3, hX2_3, hX6_3]; norm_num
  have hω4 : omega4 tailWitX = 11 := by
    rw [omega4, hX0_4, hX2_4, hX6_4]; norm_num
  have hω5 : omega5 tailWitX = 9 := by
    rw [omega5, hX0_5, hX2_5, hX6_5]; norm_num
  refine ⟨⟨by linarith, by linarith, by linarith, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl ?_⟩
  · rw [Delta24, hω3, hω4, hω5]; norm_num
  · ext c; fin_cases c <;> simp [tailWitX] <;> norm_num
  · rw [hX2_3]; norm_num
  · simp [tailWitF, tailWitN, tailWitC, tailWitX, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [tailWitF, tailWitN, tailWitC, tailWitX, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · rw [hX6_3]; norm_num
  · simp [tailWitF, tailWitN, tailWitC, tailWitX, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [tailWitF, tailWitN, tailWitC, tailWitX, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [tailWitF, tailWitN, tailWitC, tailWitX, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

end Sat

end Minimality.T24.TailLabels
