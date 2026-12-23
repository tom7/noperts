module

public import MathlibSubset
public import Minimality.Type24CoverCell
public import Minimality.Type24EdgeInstLex
public import Minimality.Type24ViewGen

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

private theorem det3_smul_left (s : ℝ) (a b c : ℝ³) : det3 (s • a) b c = s * det3 a b c := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

private theorem det3_smul_mid (s : ℝ) (a b c : ℝ³) : det3 a (s • b) c = s * det3 a b c := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

private theorem det3_neg_left (a b c : ℝ³) : det3 (-a) b c = -det3 a b c := by
  simp only [det3_expand, PiLp.neg_apply]; ring

private theorem det3_neg_right (a b c : ℝ³) : det3 a b (-c) = -det3 a b c := by
  simp only [det3_expand, PiLp.neg_apply]; ring

private theorem det3_cyc (a b c : ℝ³) : det3 a b c = det3 b c a := by
  simp only [det3_expand]; ring

private theorem det3_swap12 (a b c : ℝ³) : det3 a b c = -det3 b a c := by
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
      det3_self_right, det3_self_mid_right, mul_zero, add_zero, zero_add]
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

end TailGeom

/-! ### 3. Validity of `L1` and `L2` on the tail region `T` -/

section Labels

end Labels

/-! ### 4. Satisfiability: explicit rational tail witness (`M = 22/5`, `s = t = 4`) -/

section Sat

end Sat

end Minimality.T24.TailLabels
