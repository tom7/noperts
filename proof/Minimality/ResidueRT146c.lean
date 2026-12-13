module

public import Minimality.TriView146
public import Minimality.ResidueRT146b
public import Minimality.ResidueRT246
public import Minimality.TailR0E1Pos
public import Minimality.TailResidueRCell

@[expose] public section

/-!
# ResidueRT146c: A299 Lemma 1, Theorem 1 (`046 ≤ 0` closer at T146 for `Dcls ≥ 0`), and A296 Theorem 2

* **A299 Lemma 1 (`t146_h3_lt_h2`):** on `Tail` (`gdet < 0`, `1 < q`, `c < 1`), at any T146 view
  `b ⟂ x 4 - x 1, x 6 - x 1` with `0 < ⟪x 0 - x 1, b⟫`, `⟪x 3 - x 1, b⟫ < ⟪x 2 - x 1, b⟫`.
* **A299 Theorem 1 facings (`t146_f012_up_of_n4_nonpos`, `t146_f025_up_of_n4_nonpos`,
  `t146_f346_down_of_n4_nonpos`):** for `Dcls ≥ 0`, `0 ≤ X_E1`, `016` facing (`wv1 x b < 0`),
  and `046` not facing (`⟪F.N 4, b⟫ ≤ 0`), `012` and `025` are strictly UP and `346` is strictly DOWN.
* **A299 Theorem 1 closer (`t146_close_of_n4_nonpos`):** closes `Gen.LexAny F` via
  `TriView146.lexAny_of_t146` unless `T146Tie436 F b` (`⟪F.N 4, b⟫ = 0 ∨ ⟪F.N 3, b⟫ = 0 ∨ ⟪F.N 6, b⟫ = 0`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace Matrix

namespace Minimality.ResidueRT146c

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.TailK2Close
  Minimality.TailK2Wire Minimality.TailSplit Minimality.ResidueRWindow Minimality.T24.ResidueRows
  Minimality.RimCell Minimality.Frame Minimality.ResidueRT246 Minimality.TriView246
  Minimality.TriView246Tie Minimality.TriView146 Minimality.ResidueRT146b
  Minimality.TailLam2Split Minimality.T24.Cell Minimality.TailR0Wedge
  Minimality.TailR0E1Pos Minimality.TailResidueU47Lex Minimality.TailResidueRCell
  Minimality.T24.Corner Minimality.TailFlipFacet Minimality.TailR0Cells
  Minimality.TailR0Rows Minimality.TailCornerAP

variable {x : Fin 7 → ℝ³}

/-- Residual edge-on tie predicate at T146 when `046` is weakly down. -/
def T146Tie436 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (b : ℝ³) : Prop :=
  ⟪F.N 4, b⟫ = 0 ∨ ⟪F.N 3, b⟫ = 0 ∨ ⟪F.N 6, b⟫ = 0

/-- **A299 Lemma 1:** `h3 < h2` at any T146 view `b` on `Tail` with `c < 1`. -/
theorem t146_h3_lt_h2 {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (C : TailCtx x F s t)
    (hc : Yf x 4 2 < 1) {b : ℝ³} (hb4 : ⟪x 4 - x 1, b⟫ = 0) (hb6 : ⟪x 6 - x 1, b⟫ = 0)
    (h0 : 0 < ⟪x 0 - x 1, b⟫) :
    ⟪x 3 - x 1, b⟫ < ⟪x 2 - x 1, b⟫ := by
  obtain ⟨ha, hB⟩ := yf4_pos F
  have y4 := inner_frame1 F b 4
  have y3 := inner_frame1 F b 3
  rw [hb4, hb6] at y4
  rw [hb6] at y3
  have hg : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) -
      (Yf x 3 1 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) < 0 := by
    have B : ResidueRWindow.Basis x := ⟨C.facts.hY0, C.facts.hY1, C.facts.hY2, C.facts.hY6⟩
    have h := C.hg
    rw [ResidueRWindow.gdet_unfold B] at h
    linarith
  have key : Yf x 4 1 * (⟪x 2 - x 1, b⟫ - ⟪x 3 - x 1, b⟫) =
      ((Yf x 3 1 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) +
        (1 - Yf x 4 2) * (Yf x 3 1 - 1) + Yf x 4 1 * Yf x 3 2) * ⟪x 0 - x 1, b⟫ := by
    linear_combination (Yf x 3 1 - 1) * y4 - Yf x 4 1 * y3
  have hpos : 0 < Yf x 4 1 * (⟪x 2 - x 1, b⟫ - ⟪x 3 - x 1, b⟫) := by
    rw [key]
    refine mul_pos ?_ h0
    have t1 : 0 < (Yf x 3 1 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) -
        Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) := by linarith
    have t2 : 0 < (1 - Yf x 4 2) * (Yf x 3 1 - 1) :=
      mul_pos (sub_pos.2 hc) (sub_pos.2 C.hq1)
    have t3 : 0 < Yf x 4 1 * Yf x 3 2 := mul_pos hB C.facts.p32
    linarith
  have := (mul_pos_iff_of_pos_left hB).1 hpos
  linarith

/-- Sign equivalence: `0 < ⟪F.N 1, b⟫ ↔ wv1 x b < 0`. -/
theorem f016_iff_wv1_neg (F : S0xFac 9 s0x_S24 x) (b : ℝ³) :
    0 < ⟪F.N 1, b⟫ ↔ wv1 x b < 0 := by
  have k1 := frame_facing F b 1
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at k1
  have hD2 := Dapex_sq_pos F
  have hn12 : 0 < -F.f 1 (x 2) := by linarith [F.neg 1 2 (by decide)]
  constructor
  · intro h
    have : 0 < -F.f 1 (x 2) * (-wv1 x b) := by
      have : Dapex x ^ 2 * ⟪F.N 1, b⟫ = -F.f 1 (x 2) * (-wv1 x b) := by linarith
      rw [← this]; exact mul_pos hD2 h
    have := (mul_pos_iff_of_pos_left hn12).1 this
    linarith
  · intro h
    have : 0 < Dapex x ^ 2 * ⟪F.N 1, b⟫ := by
      have : Dapex x ^ 2 * ⟪F.N 1, b⟫ = -F.f 1 (x 2) * (-wv1 x b) := by linarith
      rw [this]; exact mul_pos hn12 (neg_pos.2 h)
    exact (mul_pos_iff_of_pos_left hD2).1 this

/-- Sign equivalence: `0 < wv0 x b ↔ ⟪F.N 5, b⟫ < 0`. -/
theorem wv0_pos_iff_f126_neg (F : S0xFac 9 s0x_S24 x) (b : ℝ³) :
    0 < wv0 x b ↔ ⟪F.N 5, b⟫ < 0 := by
  have k5 := frame_facing F b 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at k5
  have hD2 := Dapex_sq_pos F
  have hn50 : 0 < -F.f 5 (x 0) := by linarith [F.neg 5 0 (by decide)]
  constructor
  · intro h
    have : Dapex x ^ 2 * ⟪F.N 5, b⟫ < 0 := by
      have : Dapex x ^ 2 * ⟪F.N 5, b⟫ = -(-F.f 5 (x 0) * wv0 x b) := by linarith
      rw [this]; exact neg_neg_of_pos (mul_pos hn50 h)
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hD2.le hc]
  · intro h
    have : 0 < -F.f 5 (x 0) * wv0 x b := by
      have : -F.f 5 (x 0) * wv0 x b = -(Dapex x ^ 2 * ⟪F.N 5, b⟫) := by linarith
      rw [this]; exact neg_pos.2 (mul_neg_of_pos_of_neg hD2 h)
    exact (mul_pos_iff_of_pos_left hn50).1 this

/-- Sign equivalence: `⟪F.N 4, b⟫ ≤ 0 ↔ wv0 x b - o4 * wv1 x b + wv2 x b ≤ 0`. -/
theorem f046_nonpos_iff {s t o3 o4 o5 : ℝ} (F : S0xFac 9 s0x_S24 x) (b : ℝ³)
    (h : YCham x s t o3 o4 o5) :
    ⟪F.N 4, b⟫ ≤ 0 ↔ wv0 x b - o4 * wv1 x b + wv2 x b ≤ 0 := by
  have hs4 := s4_eq F b h
  have hD2 := Dapex_sq_pos F
  have hn41 : 0 < -F.f 4 (x 1) := by linarith [F.neg 4 1 (by decide)]
  constructor
  · intro h4
    have : -F.f 4 (x 1) * (wv0 x b - o4 * wv1 x b + wv2 x b) ≤ 0 := by
      rw [← hs4]; exact mul_nonpos_of_nonneg_of_nonpos hD2.le h4
    by_contra hc; push Not at hc
    nlinarith [mul_pos hn41 hc]
  · intro hw4
    have : Dapex x ^ 2 * ⟪F.N 4, b⟫ ≤ 0 := by
      rw [hs4]; exact mul_nonpos_of_nonneg_of_nonpos hn41.le hw4
    by_contra hc; push Not at hc
    nlinarith [mul_pos hD2 hc]

/-- **A299 Theorem 1 (`012` strictly UP):** from `0 < wv0`, `wv1 < 0`, `046 ≤ 0`. -/
theorem t146_f012_up_of_n4_nonpos {s t o3 o4 o5 : ℝ}
    (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (h : YCham x s t o3 o4 o5)
    (hw0 : 0 < wv0 x b) (hw1 : wv1 x b < 0) (hf4 : ⟪F.N 4, b⟫ ≤ 0) :
    0 < ⟪F.N 0, b⟫ := by
  have hw4 := (f046_nonpos_iff F b h).1 hf4
  have hw2 : wv2 x b < 0 := by nlinarith [mul_pos h.po4 (neg_pos.2 hw1)]
  have k0 := frame_facing F b 0
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at k0
  have hD2 := Dapex_sq_pos F
  have hn06 : 0 < -F.f 0 (x 6) := by linarith [F.neg 0 6 (by decide)]
  have hprod : 0 < Dapex x ^ 2 * ⟪F.N 0, b⟫ := by
    have : Dapex x ^ 2 * ⟪F.N 0, b⟫ = -F.f 0 (x 6) * (-wv2 x b) := by linarith
    rw [this]; exact mul_pos hn06 (neg_pos.2 hw2)
  exact (mul_pos_iff_of_pos_left hD2).1 hprod

/-- **A299 Theorem 1 (`025` strictly UP):** from `0 < wv0`, `wv1 < 0`, `046 ≤ 0`. -/
theorem t146_f025_up_of_n4_nonpos {s t o3 o4 o5 : ℝ}
    (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (h : YCham x s t o3 o4 o5)
    (hw0 : 0 < wv0 x b) (hw1 : wv1 x b < 0) (hf4 : ⟪F.N 4, b⟫ ≤ 0) :
    0 < ⟪F.N 2, b⟫ := by
  have hw4 := (f046_nonpos_iff F b h).1 hf4
  have hT2 : 0 < wv0 x b + wv1 x b - o5 * wv2 x b := by
    have hid : wv0 x b + wv1 x b - o5 * wv2 x b =
        (1 + o5) * wv0 x b + (o4 * o5 - 1) * (-wv1 x b) +
          o5 * (-(wv0 x b - o4 * wv1 x b + wv2 x b)) := by ring
    rw [hid]
    have t1 : 0 < (1 + o5) * wv0 x b := mul_pos (by linarith [h.po5]) hw0
    have t2 : 0 < (o4 * o5 - 1) * (-wv1 x b) :=
      mul_pos (sub_pos.2 h.p45) (neg_pos.2 hw1)
    have t3 : 0 ≤ o5 * (-(wv0 x b - o4 * wv1 x b + wv2 x b)) :=
      mul_nonneg h.po5.le (neg_nonneg.2 hw4)
    linarith
  have hs2 := s2_eq F b h
  have hD2 := Dapex_sq_pos F
  have hn21 : 0 < -F.f 2 (x 1) := by linarith [F.neg 2 1 (by decide)]
  have hprod : 0 < Dapex x ^ 2 * ⟪F.N 2, b⟫ := by
    rw [hs2]; exact mul_pos hn21 hT2
  exact (mul_pos_iff_of_pos_left hD2).1 hprod

/-- **A299 Theorem 1 (`346` strictly DOWN):** for `Dcls ≥ 0`, `a q - B p > 0`, `0 < wv0`, `wv1 < 0`, `046 ≤ 0`. -/
theorem t146_f346_down_of_n4_nonpos {s t o3 o4 o5 : ℝ}
    (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (h : YCham x s t o3 o4 o5)
    (hD : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2))
    (hH : 0 < Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * Yf x 4 1)
    (hw0 : 0 < wv0 x b) (hw1 : wv1 x b < 0) (hf4 : ⟪F.N 4, b⟫ ≤ 0) :
    ⟪F.N 8, b⟫ < 0 := by
  have hw4 := (f046_nonpos_iff F b h).1 hf4
  have k := frame_facing F b 8
  have e3 := TailR0Cells.fac_eval_Yf F 8 3
  have e4 := TailR0Cells.fac_eval_Yf F 8 4
  rw [F.zero 8 6 (by decide)] at k e3 e4
  rw [F.zero 8 3 (by decide)] at e3
  rw [F.zero 8 4 (by decide)] at e4
  have n81 := F.neg 8 1 (by decide)
  have h8 : 0 < -F.f 8 (x 1) := by linarith
  have hA : (Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * Yf x 4 1) * (F.f 8 (x 0) - F.f 8 (x 1)) =
      (Yf x 3 1 * (1 - Yf x 4 2) - Yf x 4 1 * (1 - Yf x 3 2)) * (-F.f 8 (x 1)) := by
    linear_combination Yf x 4 1 * e3 + (-Yf x 3 1) * e4
  have hB : (Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * Yf x 4 1) * (F.f 8 (x 2) - F.f 8 (x 1)) =
      (Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2)) * (-F.f 8 (x 1)) := by
    linear_combination (-Yf x 4 0) * e3 + Yf x 3 0 * e4
  have hS : (Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * Yf x 4 1) * (Dapex x ^ 2 * ⟪F.N 8, b⟫) =
      (-F.f 8 (x 1)) * (
        (Yf x 3 1 * (1 - Yf x 4 2) - Yf x 4 1 * (1 - Yf x 3 2)) * wv0 x b +
        (Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2)) * wv1 x b +
        (Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * Yf x 4 1) * wv2 x b) := by
    linear_combination (Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * Yf x 4 1) * k +
      wv0 x b * hA + wv1 x b * hB
  have hcomb : (Yf x 3 1 * (1 - Yf x 4 2) - Yf x 4 1 * (1 - Yf x 3 2)) * wv0 x b +
      (Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2)) * wv1 x b +
      (Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * Yf x 4 1) * wv2 x b =
      -Yf x 4 1 * (1 + o4 * Yf x 3 1 - Yf x 3 0 - Yf x 3 2) * wv0 x b -
      ((Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2)) +
        o4 * (Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * Yf x 4 1)) * (-wv1 x b) -
      (Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * Yf x 4 1) * (-(wv0 x b - o4 * wv1 x b + wv2 x b)) := by
    have he4 := h.e4
    linear_combination -(Yf x 3 1 * wv0 x b) * he4
  have hneg : (Yf x 3 1 * (1 - Yf x 4 2) - Yf x 4 1 * (1 - Yf x 3 2)) * wv0 x b +
      (Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2)) * wv1 x b +
      (Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * Yf x 4 1) * wv2 x b < 0 := by
    rw [hcomb]
    have t1 : 0 < Yf x 4 1 * (1 + o4 * Yf x 3 1 - Yf x 3 0 - Yf x 3 2) * wv0 x b :=
      mul_pos (mul_pos h.pb4 (by linarith [h.l046_3])) hw0
    have t2 : 0 < ((Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2)) +
        o4 * (Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * Yf x 4 1)) * (-wv1 x b) :=
      mul_pos (by nlinarith [mul_pos h.po4 hH]) (neg_pos.2 hw1)
    have t3 : 0 ≤ (Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * Yf x 4 1) *
        (-(wv0 x b - o4 * wv1 x b + wv2 x b)) :=
      mul_nonneg hH.le (neg_nonneg.2 hw4)
    linarith
  have hprod : (Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * Yf x 4 1) * (Dapex x ^ 2 * ⟪F.N 8, b⟫) < 0 := by
    rw [hS]; exact mul_neg_of_pos_of_neg h8 hneg
  have hD2 := Dapex_sq_pos F
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hH.le (mul_nonneg hD2.le hc)]

/-- **A299 Theorem 1 closer (`046 ≤ 0` at T146 for `Dcls ≥ 0`):** closes `Gen.LexAny F`
unless `T146Tie436 F b`. -/
theorem t146_close_of_n4_nonpos {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hdom : CoreRestDomain x F s t)
    (hT : Tail x) (C : TailCtx x F s t) (hK : ¬ CellK2 x) (hpa : Yf x 3 0 < Yf x 4 0)
    (hcr : Yf x 4 2 ≤ Yf x 3 2) (hr1 : Yf x 3 2 < 1)
    (hD : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2))
    (hXE1 : 0 ≤ X_E1 x) {b : ℝ³} (hb4 : ⟪x 4 - x 1, b⟫ = 0) (hb6 : ⟪x 6 - x 1, b⟫ = 0)
    (h0 : 0 < ⟪x 0 - x 1, b⟫) (hw0 : 0 < wv0 x b) (hw1 : wv1 x b < 0)
    (hf4 : ⟪F.N 4, b⟫ ≤ 0) (hnt : ¬ T146Tie436 F b) :
    Gen.LexAny F := by
  have C24 := T24.chamber24_of_hole hdom
  have h := C24.cham
  have B : ResidueRWindow.Basis x := ⟨C.facts.hY0, C.facts.hY1, C.facts.hY2, C.facts.hY6⟩
  have hbU := ResidueRShape.bU_pos B h hT hK hpa hcr
  have hc1 : Yf x 4 2 < 1 := lt_of_le_of_lt hcr hr1
  have hbq : Yf x 4 1 ≤ Yf x 3 1 := by
    have nc := C24.noCell.1.2.2.2.1
    have co := (NoCell24.coords_of_facts C.facts).2.1
    simp only [NoCell24.Cfg.q, NoCell24.cfgY] at nc
    change frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1
    rw [co]; exact nc
  have hH3 := ResidueRShape.H3_neg_core hpa hbq C.facts.p40 C.facts.p41
  have hH3' : 0 < Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * Yf x 4 1 := by linarith
  have he : 1 < Yf x 5 1 :=
    OffBandT2Rows.e_gt_one_T2 C.facts.p41 C.facts.p50 C.facts.p52 C.hA4.le (by linarith [hbU])
  have f0 := t146_f012_up_of_n4_nonpos F b h hw0 hw1 hf4
  have f1 := (f016_iff_wv1_neg F b).2 hw1
  have f2 := t146_f025_up_of_n4_nonpos F b h hw0 hw1 hf4
  have f5 := (wv0_pos_iff_f126_neg F b).1 hw0
  have f7 := t146_f236_down_of_XE1 F hdom.1 h hXE1 hb6 hw0 hw1
  have f8 := t146_f346_down_of_n4_nonpos F b h hD hH3' hw0 hw1 hf4
  have f4lt : ⟪F.N 4, b⟫ < 0 := lt_of_le_of_ne hf4 (fun h0' => hnt (Or.inl h0'))
  have g3 : ⟪F.N 3, b⟫ ≠ 0 := fun h0' => hnt (Or.inr (Or.inl h0'))
  have g6 : ⟪F.N 6, b⟫ ≠ 0 := fun h0' => hnt (Or.inr (Or.inr h0'))
  obtain ⟨ha, hB⟩ := yf4_pos F
  have y4 := inner_frame1 F b 4
  rw [hb4, hb6] at y4
  have h2 : ⟪x 2 - x 1, b⟫ < 0 := by nlinarith [mul_pos ha h0]
  have h3 : ⟪x 3 - x 1, b⟫ < 0 := by
    have := t146_h3_lt_h2 F C hc1 hb4 hb6 h0
    linarith
  have z52 : ⟪x 5, b⟫ < ⟪x 2, b⟫ := by
    have := h5_lt_h2 F hb4 hb6 h0 (by linarith [hbU]) hc1 he C.facts.p52
    simpa [inner_sub_left] using this
  have h5 : ⟪x 5 - x 1, b⟫ < 0 := by
    simp only [inner_sub_left] at z52 h2 ⊢; linarith
  have z32 : ⟪x 3, b⟫ < ⟪x 2, b⟫ := by
    have := t146_h3_lt_h2 F C hc1 hb4 hb6 h0
    simpa [inner_sub_left] using this
  have hη : ∀ v ∈ offs146, Minimality.T24.ViewGen.SgnRel (sg246 (eta146 v)) ⟪x v - x 1, b⟫ := by
    intro v hv
    simp only [offs146, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [h0, h2, h3, h5]
  have hex : ∀ q ∈ [((5 : Fin 7), (2 : Fin 7)), ((3 : Fin 7), (2 : Fin 7))],
      ⟪x q.1, b⟫ < ⟪x q.2, b⟫ := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    exacts [z52, z32]
  obtain ⟨s3, hs3⟩ := sgn246_of_ne g3
  obtain ⟨s6, hs6⟩ := sgn246_of_ne g6
  have hok : t146OK eta146 [(5, 2), (3, 2)] ![true, true, true, s3, false, false, s6, false, false] = true := by
    cases s3 <;> cases s6 <;> decide
  exact lexAny_of_t146 F b hb4 hb6 eta146 hη _ hex
    ![true, true, true, s3, false, false, s6, false, false]
    (fun t => by
      fin_cases t <;> simp [sg246, Minimality.T24.ViewGen.SgnRel] <;>
        first | exact f0 | exact f1 | exact f2 | exact hs3 | exact f4lt | exact f5 | exact hs6 | exact f7 | exact f8)
    hok

/-! ### Part 2: A296 Theorem 2 (`016` faces `b` under `Phi ≥ 0`) and cell narrowing -/

/-- `v47` covector in `Yf` frame: `(1 + o4, 1 + o3, o3 * o4 - 1)`. -/
def v47_0 (o4 : ℝ) : ℝ := 1 + o4
def v47_1 (o3 : ℝ) : ℝ := 1 + o3
def v47_2 (o3 o4 : ℝ) : ℝ := o3 * o4 - 1

/-- `z = G * v47` components in `frameGram`. -/
noncomputable def z47_0 (x : Fin 7 → ℝ³) (o3 o4 : ℝ) : ℝ :=
  g00 x * v47_0 o4 + g01 x * v47_1 o3 + g02 x * v47_2 o3 o4
noncomputable def z47_2 (x : Fin 7 → ℝ³) (o3 o4 : ℝ) : ℝ :=
  g01 x * v47_0 o4 + g11 x * v47_1 o3 + g12 x * v47_2 o3 o4
noncomputable def z47_6 (x : Fin 7 → ℝ³) (o3 o4 : ℝ) : ℝ :=
  g02 x * v47_0 o4 + g12 x * v47_1 o3 + g22 x * v47_2 o3 o4

noncomputable def RZ06 (x : Fin 7 → ℝ³) (o3 o4 : ℝ) : ℝ := z47_0 x o3 o4 - z47_6 x o3 o4
noncomputable def RZ05 (x : Fin 7 → ℝ³) (o3 o4 : ℝ) : ℝ :=
  (1 - Yf x 5 0) * z47_0 x o3 o4 - Yf x 5 1 * z47_2 x o3 o4 - Yf x 5 2 * z47_6 x o3 o4

/-- A296 §4 shape quantity `Phi`. -/
noncomputable def Phi (x : Fin 7 → ℝ³) (o3 o4 : ℝ) : ℝ :=
  Yf x 4 0 * (Yf x 5 1 * v47_2 o3 o4 - Yf x 5 2 * v47_1 o3) -
    (Yf x 4 1 + Yf x 4 2 - 1) * (v47_1 o3 * (1 - Yf x 5 0) + Yf x 5 1 * v47_0 o4)

noncomputable def M11 (x : Fin 7 → ℝ³) : ℝ := g00 x * g22 x - g02 x ^ 2

private theorem detG_pos (F : S0xFac 9 s0x_S24 x) :
    0 < g00 x * M00 x + g01 x * M01 x + g02 x * M02 x := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hE2 : 0 < (frameE x 1 0 2 6).det ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hE))
  have hdet : (frameE x 1 0 2 6).det ^ 2 =
      g00 x * M00 x + g01 x * M01 x + g02 x * M02 x := by
    have hGm : Matrix.of (CoverOB1.frameGram x 1 0 2 6) =
        Matrix.transpose (frameE x 1 0 2 6) * frameE x 1 0 2 6 := by
      ext i j
      simp only [CoverOB1.frameGram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, frameE]
      fin_cases i <;> fin_cases j <;>
        simp [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
          Real.norm_eq_abs, sq_abs, dotProduct, Fin.sum_univ_three] <;> ring
    have hdet' : (Matrix.of (CoverOB1.frameGram x 1 0 2 6)).det = (frameE x 1 0 2 6).det ^ 2 := by
      rw [hGm, Matrix.det_mul, Matrix.det_transpose]; ring
    rw [← hdet']
    simp only [Matrix.det_fin_three, Matrix.of_apply, g00, g01, g02, g11, g12, g22, M00, M01, M02]
    have s10 : CoverOB1.frameGram x 1 0 2 6 1 0 = CoverOB1.frameGram x 1 0 2 6 0 1 := by
      simp [CoverOB1.frameGram, real_inner_comm]
    have s20 : CoverOB1.frameGram x 1 0 2 6 2 0 = CoverOB1.frameGram x 1 0 2 6 0 2 := by
      simp [CoverOB1.frameGram, real_inner_comm]
    have s21 : CoverOB1.frameGram x 1 0 2 6 2 1 = CoverOB1.frameGram x 1 0 2 6 1 2 := by
      simp [CoverOB1.frameGram, real_inner_comm]
    rw [s10, s20, s21]; ring
  linarith

/-- **A296 Theorem 2:** under `OB1`, `YCham`, `0 ≤ X_E1`, `0 < RZ05`, `0 < RZ06`, `H5 < 0`,
`bU > 0`, `0 ≤ Phi`, facet `016` strictly faces `b` (`wv1 x b < 0`). -/
theorem a296_thm2 {s t o3 o4 o5 : ℝ}
    (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (h : YCham x s t o3 o4 o5)
    (hXE1 : 0 ≤ X_E1 x) (hRZ05 : 0 < RZ05 x o3 o4) (hRZ06 : 0 < RZ06 x o3 o4)
    (hH5 : Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1 < 0)
    (hbU : 0 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 1 - 1) - Yf x 4 1 * (Yf x 5 0 + Yf x 5 2))
    (hPhi : 0 ≤ Phi x o3 o4) (hc1 : Yf x 4 2 < 1)
    {b : ℝ³} (hb4 : ⟪x 4 - x 1, b⟫ = 0) (hb6 : ⟪x 6 - x 1, b⟫ = 0)
    (h0 : 0 < ⟪x 0 - x 1, b⟫) :
    wv1 x b < 0 := by
  obtain ⟨hg11, hg22, hM00⟩ := gram26_pos F
  have hD := detG_pos F
  have hGo := Minimality.T24.ChamberAssembly.frameGram_offdiag_nonpos_of_OB1 hO
  have hg01 : g01 x ≤ 0 := hGo 0 1 (by decide)
  have hg02 : g02 x ≤ 0 := hGo 0 2 (by decide)
  have hg12 : g12 x ≤ 0 := hGo 1 2 (by decide)
  have hM01 : 0 ≤ M01 x := by unfold M01; nlinarith [mul_nonneg_of_nonpos_of_nonpos hg02 hg12, mul_nonpos_of_nonpos_of_nonneg hg01 hg22.le]
  have hM02 : 0 ≤ M02 x := by unfold M02; nlinarith [mul_nonneg_of_nonpos_of_nonpos hg01 hg12, mul_nonpos_of_nonpos_of_nonneg hg02 hg11.le]
  have ha := h.pa4
  have hB := h.pb4
  have hM11_pos : 0 < M11 x := by
    have hjac : M00 x * M11 x - M01 x ^ 2 = g22 x * (g00 x * M00 x + g01 x * M01 x + g02 x * M02 x) := by
      unfold M00 M01 M02 M11; ring
    have hpos : 0 < M00 x * M11 x := by
      nlinarith [sq_nonneg (M01 x), mul_pos hg22 hD]
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hM00.le hc]
  -- Relate wv1 x b to w1 := B * M01 - a * M11
  have y4 := inner_frame1 F b 4
  rw [hb4, hb6] at y4
  set κ := ⟪x 0 - x 1, b⟫ / Yf x 4 1
  have hκ : 0 < κ := div_pos h0 hB
  have hu0 : ⟪x 0 - x 1, b⟫ = κ * Yf x 4 1 := (div_mul_cancel₀ _ hB.ne').symm
  have hu2 : ⟪x 2 - x 1, b⟫ = -κ * Yf x 4 0 := by
    have h1 : Yf x 4 1 * ⟪x 2 - x 1, b⟫ = -(Yf x 4 0 * ⟪x 0 - x 1, b⟫) := by linarith
    have h2 : Yf x 4 1 * ⟪x 2 - x 1, b⟫ = Yf x 4 1 * (-κ * Yf x 4 0) := by
      rw [h1, hu0]; ring
    exact mul_left_cancel₀ hB.ne' h2
  have ff0 := frame_facing_N (x := x) b (x 0 - x 1)
  have ff2 := frame_facing_N (x := x) b (x 2 - x 1)
  have ff6 := frame_facing_N (x := x) b (x 6 - x 1)
  rw [hb6, mul_zero] at ff6
  have hg00' : g00 x = ⟪x 0 - x 1, x 0 - x 1⟫ := by rw [real_inner_self_eq_norm_sq]; simp [g00, CoverOB1.frameGram]
  have hg01' : g01 x = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [g01, CoverOB1.frameGram]
  have hg02' : g02 x = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [g02, CoverOB1.frameGram]
  have hg11' : g11 x = ⟪x 2 - x 1, x 2 - x 1⟫ := by rw [real_inner_self_eq_norm_sq]; simp [g11, CoverOB1.frameGram]
  have hg12' : g12 x = ⟪x 2 - x 1, x 6 - x 1⟫ := by simp [g12, CoverOB1.frameGram]
  have hg22' : g22 x = ⟪x 6 - x 1, x 6 - x 1⟫ := by rw [real_inner_self_eq_norm_sq]; simp [g22, CoverOB1.frameGram]
  have e0 : g00 x * wv0 x b + g01 x * wv1 x b + g02 x * wv2 x b = Dapex x ^ 2 * (κ * Yf x 4 1) := by
    rw [hg00', hg01', hg02']; linear_combination -ff0 + Dapex x ^ 2 * hu0
  have e1 : g01 x * wv0 x b + g11 x * wv1 x b + g12 x * wv2 x b = Dapex x ^ 2 * (-κ * Yf x 4 0) := by
    rw [hg01', hg11', hg12', real_inner_comm (x 2 - x 1) (x 0 - x 1)]; linear_combination -ff2 + Dapex x ^ 2 * hu2
  have e2 : g02 x * wv0 x b + g12 x * wv1 x b + g22 x * wv2 x b = 0 := by
    rw [hg02', hg12', hg22', real_inner_comm (x 6 - x 1) (x 0 - x 1), real_inner_comm (x 6 - x 1) (x 2 - x 1)]
    linear_combination -ff6
  have hw1_eq : (g00 x * M00 x + g01 x * M01 x + g02 x * M02 x) * wv1 x b =
      Dapex x ^ 2 * κ * (Yf x 4 1 * M01 x - Yf x 4 0 * M11 x) := by
    have hid : (g00 x * M00 x + g01 x * M01 x + g02 x * M02 x) * wv1 x b =
        M01 x * (g00 x * wv0 x b + g01 x * wv1 x b + g02 x * wv2 x b) +
        M11 x * (g01 x * wv0 x b + g11 x * wv1 x b + g12 x * wv2 x b) +
        (-(g00 x * g12 x - g01 x * g02 x)) * (g02 x * wv0 x b + g12 x * wv1 x b + g22 x * wv2 x b) := by
      unfold M00 M01 M02 M11; ring
    rw [hid, e0, e1, e2]; ring
  -- Now prove Yf x 4 1 * M01 x - Yf x 4 0 * M11 x < 0 by A296 Thm 2
  suffices hneg : Yf x 4 1 * M01 x - Yf x 4 0 * M11 x < 0 by
    have hD2 := Dapex_sq_pos F
    have hprod : (g00 x * M00 x + g01 x * M01 x + g02 x * M02 x) * wv1 x b < 0 := by
      rw [hw1_eq]; exact mul_neg_of_pos_of_neg (mul_pos hD2 hκ) hneg
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hD.le hc]
  by_contra hw1_ge
  push Not at hw1_ge
  have hv0 : 0 < v47_0 o4 := by unfold v47_0; linarith [h.po4]
  have hv1 : 0 < v47_1 o3 := by unfold v47_1; linarith [h.po3]
  have hv2 : 0 < v47_2 o3 o4 := by unfold v47_2; linarith [h.p34]
  have hM3 : Yf x 4 1 * v47_0 o4 - Yf x 4 0 * v47_1 o3 =
      -((Yf x 4 0 * o3 - Yf x 4 1) + (1 - Yf x 4 2)) := by
    unfold v47_0 v47_1
    have he4 := h.e4
    linarith
  have hM3_neg : Yf x 4 1 * v47_0 o4 - Yf x 4 0 * v47_1 o3 < 0 := by
    rw [hM3]
    linarith [h.c3', hc1]
  -- Step 1: g22 * z0 - g02 * z6 < 0
  have hgz0_eq : g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4 =
      v47_0 o4 * M11 x - v47_1 o3 * M01 x := by
    unfold z47_0 z47_6 M11 M01; ring
  have hgz0_neg : g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4 < 0 := by
    have hBprod : Yf x 4 1 * (g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4) < 0 := by
      rw [hgz0_eq]
      nlinarith [mul_nonneg hv1.le hw1_ge, mul_neg_of_neg_of_pos hM3_neg hM11_pos]
    by_contra hc; push Not at hc
    linarith [mul_nonneg hB.le hc]
  -- Step 2: z6 < 0
  have hz6_neg : z47_6 x o3 o4 < 0 := by
    by_contra hz6
    push Not at hz6
    have hg02_nonpos : g02 x * z47_6 x o3 o4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg02 hz6
    have hz0_neg : z47_0 x o3 o4 < 0 := by
      by_contra hz0; push Not at hz0
      nlinarith [mul_nonneg hg22.le hz0]
    unfold RZ06 at hRZ06
    linarith
  -- Step 3: B * (g22 * z2 - g12 * z6) > a * (g02 * z6 - g22 * z0) > 0
  have hgz2_eq : g22 x * z47_2 x o3 o4 - g12 x * z47_6 x o3 o4 =
      v47_1 o3 * M00 x - v47_0 o4 * M01 x := by
    unfold z47_2 z47_6 M00 M01; ring
  have hdet_id : M11 x * (v47_1 o3 * M00 x - v47_0 o4 * M01 x) -
      M01 x * (v47_1 o3 * M01 x - v47_0 o4 * M11 x) =
      v47_1 o3 * g22 x * (g00 x * M00 x + g01 x * M01 x + g02 x * M02 x) := by
    unfold M00 M01 M02 M11; ring
  have hstep3 : Yf x 4 0 * (g02 x * z47_6 x o3 o4 - g22 x * z47_0 x o3 o4) <
      Yf x 4 1 * (g22 x * z47_2 x o3 o4 - g12 x * z47_6 x o3 o4) := by
    have hM11prod : 0 < M11 x * (Yf x 4 1 * (g22 x * z47_2 x o3 o4 - g12 x * z47_6 x o3 o4) -
        Yf x 4 0 * (g02 x * z47_6 x o3 o4 - g22 x * z47_0 x o3 o4)) := by
      rw [hgz2_eq, ← neg_sub (g22 x * z47_0 x o3 o4) (g02 x * z47_6 x o3 o4), hgz0_eq]
      have hsub : M11 x * (Yf x 4 1 * (v47_1 o3 * M00 x - v47_0 o4 * M01 x) -
          Yf x 4 0 * -(v47_0 o4 * M11 x - v47_1 o3 * M01 x)) =
          Yf x 4 1 * (M11 x * (v47_1 o3 * M00 x - v47_0 o4 * M01 x) -
            M01 x * (v47_1 o3 * M01 x - v47_0 o4 * M11 x)) +
          (Yf x 4 1 * M01 x - Yf x 4 0 * M11 x) * (v47_1 o3 * M01 x - v47_0 o4 * M11 x) := by ring
      rw [hsub, hdet_id]
      have ht1 : 0 < Yf x 4 1 * (v47_1 o3 * g22 x * (g00 x * M00 x + g01 x * M01 x + g02 x * M02 x)) :=
        mul_pos hB (mul_pos (mul_pos hv1 hg22) hD)
      have ht2 : 0 ≤ (Yf x 4 1 * M01 x - Yf x 4 0 * M11 x) * (v47_1 o3 * M01 x - v47_0 o4 * M11 x) := by
        have hpos' : 0 < v47_1 o3 * M01 x - v47_0 o4 * M11 x := by linarith [hgz0_eq, hgz0_neg]
        exact mul_nonneg hw1_ge hpos'.le
      linarith
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hM11_pos.le (sub_nonneg.2 hc)]
  -- Step 4 & 5: decompose a * g22 * RZ05 and contradict 0 < RZ05
  have hRZ05_id : Yf x 4 0 * g22 x * RZ05 x o3 o4 =
      (Yf x 4 0 * (1 - Yf x 5 0) * (g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4) -
        Yf x 4 0 * Yf x 5 1 * (g22 x * z47_2 x o3 o4 - g12 x * z47_6 x o3 o4)) +
      Yf x 4 0 * ((1 - Yf x 5 0) * (-g02 x) - Yf x 5 1 * (-g12 x) + Yf x 5 2 * g22 x) *
        (-z47_6 x o3 o4) := by
    unfold RZ05; ring
  have h12_neg : Yf x 4 0 * (1 - Yf x 5 0) * (g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4) -
      Yf x 4 0 * Yf x 5 1 * (g22 x * z47_2 x o3 o4 - g12 x * z47_6 x o3 o4) < 0 := by
    have hB12 : Yf x 4 1 * (Yf x 4 0 * (1 - Yf x 5 0) * (g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4) -
        Yf x 4 0 * Yf x 5 1 * (g22 x * z47_2 x o3 o4 - g12 x * z47_6 x o3 o4)) < 0 := by
      have hae : 0 < Yf x 4 0 * Yf x 5 1 := mul_pos ha h.pb5
      have hlt : Yf x 4 0 * Yf x 5 1 * (Yf x 4 0 * (g02 x * z47_6 x o3 o4 - g22 x * z47_0 x o3 o4)) <
          Yf x 4 0 * Yf x 5 1 * (Yf x 4 1 * (g22 x * z47_2 x o3 o4 - g12 x * z47_6 x o3 o4)) :=
        mul_lt_mul_of_pos_left hstep3 hae
      have hcomb : Yf x 4 1 * (Yf x 4 0 * (1 - Yf x 5 0) * (g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4)) -
          Yf x 4 0 * Yf x 5 1 * (Yf x 4 0 * (g02 x * z47_6 x o3 o4 - g22 x * z47_0 x o3 o4)) =
          Yf x 4 0 * (Yf x 4 1 + (Yf x 4 0 * Yf x 5 1 - Yf x 4 1 * Yf x 5 0)) *
            (g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4) := by ring
      have hfac_pos : 0 < Yf x 4 0 * (Yf x 4 1 + (Yf x 4 0 * Yf x 5 1 - Yf x 4 1 * Yf x 5 0)) :=
        mul_pos ha (by linarith [hH5])
      have hprod_neg := mul_neg_of_pos_of_neg hfac_pos hgz0_neg
      linarith
    by_contra hc; push Not at hc
    linarith [mul_nonneg hB.le hc]
  -- Step 5: sign of 3rd term via ev2 - fv1 > 0 and X_E1 ≥ 0
  have hev : 0 < Yf x 5 1 * v47_2 o3 o4 - Yf x 5 2 * v47_1 o3 := by
    have hbU_fac : Yf x 4 1 * (o4 * Yf x 5 1 - Yf x 5 2 - (o4 + Yf x 5 0)) =
        (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 1 - 1) - Yf x 4 1 * (Yf x 5 0 + Yf x 5 2) := by
      have he4 := h.e4
      linear_combination -(Yf x 5 1 - 1) * he4
    have hcore : 0 < o4 * Yf x 5 1 - Yf x 5 2 - (o4 + Yf x 5 0) := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hB.le hc]
    have hid : Yf x 5 1 * v47_2 o3 o4 - Yf x 5 2 * v47_1 o3 =
        o3 * (o4 * Yf x 5 1 - Yf x 5 2 - (o4 + Yf x 5 0)) +
          (o3 * o4 - 1) + (1 + o3 * Yf x 5 0 - Yf x 5 1 - Yf x 5 2) := by
      unfold v47_1 v47_2; ring
    rw [hid]
    linarith [mul_pos h.po3 hcore, h.p34, h.l236_5]
  have hz6_rel : v47_1 o3 * (-g12 x) > v47_2 o3 o4 * g22 x - v47_0 o4 * (-g02 x) := by
    unfold z47_6 at hz6_neg; linarith
  have hXE1_g02 : Yf x 4 0 * (-g02 x) ≤ (Yf x 4 1 + Yf x 4 2 - 1) * g22 x := by
    have haM02 : Yf x 4 0 * M02 x ≤ (Yf x 4 1 + Yf x 4 2 - 1) * M00 x := by
      unfold X_E1 at hXE1
      linarith [mul_nonneg ha.le hM01]
    have hMg : (-g02 x) * M00 x ≤ g22 x * M02 x := by
      have hid : g22 x * M02 x - (-g02 x) * M00 x = g22 x * (g01 x * g12 x) + (-g02 x) * g12 x ^ 2 := by
        unfold M00 M02; ring
      have ht1 : 0 ≤ g22 x * (g01 x * g12 x) := mul_nonneg hg22.le (mul_nonneg_of_nonpos_of_nonpos hg01 hg12)
      have ht2 : 0 ≤ (-g02 x) * g12 x ^ 2 := mul_nonneg (neg_nonneg.2 hg02) (sq_nonneg _)
      linarith
    have hM00_prod : Yf x 4 0 * (-g02 x) * M00 x ≤ (Yf x 4 1 + Yf x 4 2 - 1) * g22 x * M00 x := by
      calc Yf x 4 0 * (-g02 x) * M00 x = Yf x 4 0 * ((-g02 x) * M00 x) := by ring
        _ ≤ Yf x 4 0 * (g22 x * M02 x) := mul_le_mul_of_nonneg_left hMg ha.le
        _ = g22 x * (Yf x 4 0 * M02 x) := by ring
        _ ≤ g22 x * ((Yf x 4 1 + Yf x 4 2 - 1) * M00 x) := mul_le_mul_of_nonneg_left haM02 hg22.le
        _ = (Yf x 4 1 + Yf x 4 2 - 1) * g22 x * M00 x := by ring
    by_contra hc; push Not at hc
    nlinarith [mul_pos hM00 (sub_pos.2 hc)]
  have h3_neg : Yf x 4 0 * ((1 - Yf x 5 0) * (-g02 x) - Yf x 5 1 * (-g12 x) + Yf x 5 2 * g22 x) < 0 := by
    have hv1_mul : v47_1 o3 * (Yf x 4 0 * ((1 - Yf x 5 0) * (-g02 x) - Yf x 5 1 * (-g12 x) + Yf x 5 2 * g22 x)) <
        (v47_1 o3 * (1 - Yf x 5 0) + Yf x 5 1 * v47_0 o4) * (Yf x 4 0 * (-g02 x)) -
          Yf x 4 0 * (Yf x 5 1 * v47_2 o3 o4 - Yf x 5 2 * v47_1 o3) * g22 x := by
      have hae : 0 < Yf x 4 0 * Yf x 5 1 := mul_pos ha h.pb5
      have hlt := mul_lt_mul_of_pos_left hz6_rel hae
      linarith
    have hrhs_nonpos : (v47_1 o3 * (1 - Yf x 5 0) + Yf x 5 1 * v47_0 o4) * (Yf x 4 0 * (-g02 x)) -
        Yf x 4 0 * (Yf x 5 1 * v47_2 o3 o4 - Yf x 5 2 * v47_1 o3) * g22 x ≤ 0 := by
      by_cases hlin : 0 ≤ v47_1 o3 * (1 - Yf x 5 0) + Yf x 5 1 * v47_0 o4
      · have hle : (v47_1 o3 * (1 - Yf x 5 0) + Yf x 5 1 * v47_0 o4) * (Yf x 4 0 * (-g02 x)) ≤
            (v47_1 o3 * (1 - Yf x 5 0) + Yf x 5 1 * v47_0 o4) * ((Yf x 4 1 + Yf x 4 2 - 1) * g22 x) :=
          mul_le_mul_of_nonneg_left hXE1_g02 hlin
        have hPhi_eq : (v47_1 o3 * (1 - Yf x 5 0) + Yf x 5 1 * v47_0 o4) * ((Yf x 4 1 + Yf x 4 2 - 1) * g22 x) -
            Yf x 4 0 * (Yf x 5 1 * v47_2 o3 o4 - Yf x 5 2 * v47_1 o3) * g22 x = -Phi x o3 o4 * g22 x := by
          unfold Phi; ring
        have hPhi_nonpos : -Phi x o3 o4 * g22 x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hPhi) hg22.le
        linarith
      · push Not at hlin
        have ht1 : (v47_1 o3 * (1 - Yf x 5 0) + Yf x 5 1 * v47_0 o4) * (Yf x 4 0 * (-g02 x)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hlin.le (mul_nonneg ha.le (neg_nonneg.2 hg02))
        have ht2 : 0 < Yf x 4 0 * (Yf x 5 1 * v47_2 o3 o4 - Yf x 5 2 * v47_1 o3) * g22 x :=
          mul_pos (mul_pos ha hev) hg22
        linarith
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hv1.le hc]
  have hRZ05_neg : Yf x 4 0 * g22 x * RZ05 x o3 o4 < 0 := by
    rw [hRZ05_id]
    have ht3 : Yf x 4 0 * ((1 - Yf x 5 0) * (-g02 x) - Yf x 5 1 * (-g12 x) + Yf x 5 2 * g22 x) *
        (-z47_6 x o3 o4) < 0 := mul_neg_of_neg_of_pos h3_neg (neg_pos.2 hz6_neg)
    linarith
  have hRZ05_pos : 0 < Yf x 4 0 * g22 x * RZ05 x o3 o4 := mul_pos (mul_pos ha hg22) hRZ05
  linarith

/-- Existence of a T146 view `b` with `b ⟂ x 4 - x 1, x 6 - x 1` and `0 < ⟪x 0 - x 1, b⟫`. -/
theorem exists_perp146 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) :
    ∃ b : ℝ³, ⟪x 4 - x 1, b⟫ = 0 ∧ ⟪x 6 - x 1, b⟫ = 0 ∧ 0 < ⟪x 0 - x 1, b⟫ := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  let b0 := cross (x 4 - x 1) (x 6 - x 1)
  have hne : ⟪x 0 - x 1, b0⟫ ≠ 0 := by
    have h41 : x 4 - x 1 = emb (frameE x 1 0 2 6) (Yf x 4) := by
      rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 4
    have h61 : x 6 - x 1 = emb (frameE x 1 0 2 6) (Yf x 6) := by
      rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 6
    have h01 : x 0 - x 1 = emb (frameE x 1 0 2 6) (Yf x 0) := by
      rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 0
    dsimp only [b0]
    rw [real_inner_comm, h41, h61, h01, cross_emb_det]
    refine mul_ne_zero hE ?_
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, C.facts.hY0, C.facts.hY6]
    have hB : Yf x 4 1 ≠ 0 := C.facts.p41.ne'
    intro hzero; apply hB; linarith
  refine ⟨if 0 < ⟪x 0 - x 1, b0⟫ then b0 else -b0, ?_, ?_, ?_⟩
  · split_ifs
    · exact inner_cross_self_left (x 4 - x 1) (x 6 - x 1)
    · rw [inner_neg_right, neg_eq_zero]; exact inner_cross_self_left _ _
  · split_ifs
    · exact inner_cross_self_right (x 4 - x 1) (x 6 - x 1)
    · rw [inner_neg_right, neg_eq_zero]; exact inner_cross_self_right _ _
  · split_ifs with hpos
    · exact hpos
    · rw [inner_neg_right]; exact lt_of_le_of_ne (neg_nonneg.mpr (not_lt.mp hpos)) (fun h0 => hne (by linarith))

/-- At any T246 view `b'` (`b' ⟂ x 4 - x 2, x 6 - x 2`, `0 < ⟪x 1 - x 2, b'⟫`),
`⟪F.N 5, b'⟫ ≤ 0` implies `0 ≤ X_E1 x`. -/
theorem X_E1_nonneg_of_T246 (F : S0xFac 9 s0x_S24 x) {b' : ℝ³}
    (hb4 : ⟪x 4 - x 2, b'⟫ = 0) (hb6 : ⟪x 6 - x 2, b'⟫ = 0) (h1 : 0 < ⟪x 1 - x 2, b'⟫)
    (hf5 : ⟪F.N 5, b'⟫ ≤ 0) :
    0 ≤ X_E1 x := by
  have hD := detG_pos F
  have hD2 := Dapex_sq_pos F
  obtain ⟨ha, _⟩ := yf4_pos F
  have hw0 : 0 ≤ wv0 x b' := by
    have k5 := frame_facing F b' 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at k5
    have n50 : 0 < -F.f 5 (x 0) := by linarith [F.neg 5 0 (by decide)]
    have hprod : 0 ≤ (-F.f 5 (x 0)) * wv0 x b' := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hD2.le hf5]
    by_contra hc; push Not at hc
    nlinarith [mul_neg_of_pos_of_neg n50 hc]
  have hu2 : ⟪x 2 - x 1, b'⟫ = -⟪x 1 - x 2, b'⟫ := by
    rw [show x 2 - x 1 = -(x 1 - x 2) by abel, inner_neg_left]
  have hu6 : ⟪x 6 - x 1, b'⟫ = -⟪x 1 - x 2, b'⟫ := by
    have hsub : x 6 - x 1 = (x 6 - x 2) - (x 1 - x 2) := by abel
    rw [hsub, inner_sub_left, hb6, zero_sub]
  have hu4 : ⟪x 4 - x 1, b'⟫ = -⟪x 1 - x 2, b'⟫ := by
    have hsub : x 4 - x 1 = (x 4 - x 2) - (x 1 - x 2) := by abel
    rw [hsub, inner_sub_left, hb4, zero_sub]
  have y4 := inner_frame1 F b' 4
  rw [hu4, hu2, hu6] at y4
  set κ' := ⟪x 1 - x 2, b'⟫ / Yf x 4 0
  have hκ' : 0 < κ' := div_pos h1 ha
  have h1' : ⟪x 1 - x 2, b'⟫ = κ' * Yf x 4 0 := (div_mul_cancel₀ _ ha.ne').symm
  have hu0 : ⟪x 0 - x 1, b'⟫ = κ' * (Yf x 4 1 + Yf x 4 2 - 1) := by
    have hmul : Yf x 4 0 * ⟪x 0 - x 1, b'⟫ = Yf x 4 0 * (κ' * (Yf x 4 1 + Yf x 4 2 - 1)) := by
      have hlin : Yf x 4 0 * ⟪x 0 - x 1, b'⟫ = (Yf x 4 1 + Yf x 4 2 - 1) * ⟪x 1 - x 2, b'⟫ := by linarith
      rw [hlin, h1']; ring
    exact mul_left_cancel₀ ha.ne' hmul
  have ff0 := frame_facing_N (x := x) b' (x 0 - x 1)
  have ff2 := frame_facing_N (x := x) b' (x 2 - x 1)
  have ff6 := frame_facing_N (x := x) b' (x 6 - x 1)
  have hg00' : g00 x = ⟪x 0 - x 1, x 0 - x 1⟫ := by rw [real_inner_self_eq_norm_sq]; simp [g00, CoverOB1.frameGram]
  have hg01' : g01 x = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [g01, CoverOB1.frameGram]
  have hg02' : g02 x = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [g02, CoverOB1.frameGram]
  have hg11' : g11 x = ⟪x 2 - x 1, x 2 - x 1⟫ := by rw [real_inner_self_eq_norm_sq]; simp [g11, CoverOB1.frameGram]
  have hg12' : g12 x = ⟪x 2 - x 1, x 6 - x 1⟫ := by simp [g12, CoverOB1.frameGram]
  have hg22' : g22 x = ⟪x 6 - x 1, x 6 - x 1⟫ := by rw [real_inner_self_eq_norm_sq]; simp [g22, CoverOB1.frameGram]
  have e0 : g00 x * wv0 x b' + g01 x * wv1 x b' + g02 x * wv2 x b' =
      Dapex x ^ 2 * (κ' * (Yf x 4 1 + Yf x 4 2 - 1)) := by
    rw [hg00', hg01', hg02']; linear_combination -ff0 + Dapex x ^ 2 * hu0
  have e1 : g01 x * wv0 x b' + g11 x * wv1 x b' + g12 x * wv2 x b' =
      Dapex x ^ 2 * (κ' * (-Yf x 4 0)) := by
    have hlin : g01 x * wv0 x b' + g11 x * wv1 x b' + g12 x * wv2 x b' = Dapex x ^ 2 * ⟪x 2 - x 1, b'⟫ := by
      rw [hg01', hg11', hg12', real_inner_comm (x 2 - x 1) (x 0 - x 1)]
      linear_combination -ff2
    rw [hlin, hu2, h1']; ring
  have e2 : g02 x * wv0 x b' + g12 x * wv1 x b' + g22 x * wv2 x b' =
      Dapex x ^ 2 * (κ' * (-Yf x 4 0)) := by
    have hlin : g02 x * wv0 x b' + g12 x * wv1 x b' + g22 x * wv2 x b' = Dapex x ^ 2 * ⟪x 6 - x 1, b'⟫ := by
      rw [hg02', hg12', hg22', real_inner_comm (x 6 - x 1) (x 0 - x 1), real_inner_comm (x 6 - x 1) (x 2 - x 1)]
      linear_combination -ff6
    rw [hlin, hu6, h1']; ring
  have hXE1_eq : (g00 x * M00 x + g01 x * M01 x + g02 x * M02 x) * wv0 x b' =
      Dapex x ^ 2 * κ' * X_E1 x := by
    have hid : (g00 x * M00 x + g01 x * M01 x + g02 x * M02 x) * wv0 x b' =
        M00 x * (g00 x * wv0 x b' + g01 x * wv1 x b' + g02 x * wv2 x b') +
        M01 x * (g01 x * wv0 x b' + g11 x * wv1 x b' + g12 x * wv2 x b') +
        M02 x * (g02 x * wv0 x b' + g12 x * wv1 x b' + g22 x * wv2 x b') := by
      unfold M00 M01 M02; ring
    rw [hid, e0, e1, e2]
    unfold X_E1; ring
  have hprod : 0 ≤ Dapex x ^ 2 * κ' * X_E1 x := by
    rw [← hXE1_eq]; exact mul_nonneg hD.le hw0
  by_contra hc; push Not at hc
  nlinarith [mul_neg_of_pos_of_neg (mul_pos hD2 hκ') hc]

/-- Narrowed `TailResidueRU47Cells` after A296 Thm 2 and A299 Thm 1 (`046 ≤ 0` at T146). -/
def TailResidueRU47Cells2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → ¬ Q45HalfPred F → ¬ CellK2 x →
      0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → Yf x 4 2 ≤ Yf x 3 2 → 0 ≤ Lam2 x →
      U47Open' x F → ¬ IsRupert (univ.image x) →
      ∀ (b246 b146 : ℝ³),
        ⟪x 4 - x 2, b246⟫ = 0 → ⟪x 6 - x 2, b246⟫ = 0 → 0 < ⟪x 1 - x 2, b246⟫ →
        ⟪x 4 - x 1, b146⟫ = 0 → ⟪x 6 - x 1, b146⟫ = 0 → 0 < ⟪x 0 - x 1, b146⟫ →
        (Phi x (omega3 x) (omega4 x) < 0 ∨
          RZ05 x (omega3 x) (omega4 x) ≤ 0 ∨
          RZ06 x (omega3 x) (omega4 x) ≤ 0 ∨
          1 ≤ Yf x 3 2 ∨
          0 ≤ Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1 ∨
          0 < ⟪F.N 4, b146⟫ ∨
          T146Tie436 F b146 ∨
          0 ≤ ⟪F.N 7, b246⟫ ∨
          T246CellPPTieResid F b246) → False

/-- Reduction of `TailResidueRU47Cells` to `TailResidueRU47Cells2`. -/
theorem RU47Cells_of_2 (h2 : TailResidueRU47Cells2) : TailResidueRU47Cells := by
  intro x F s t hdom hT hCl hQ hK hLD hpa hcr hL2 hU hnot b246 hb4 hb6 h1 hdisj
  have C := tailCtx_of hdom hT
  obtain ⟨b146, hb14, hb16, h0⟩ := exists_perp146 C
  apply h2 x F s t hdom hT hCl hQ hK hLD hpa hcr hL2 hU hnot b246 b146 hb4 hb6 h1 hb14 hb16 h0
  rcases hdisj with f5 | f7 | htie
  · by_cases hPhi : Phi x (omega3 x) (omega4 x) < 0
    · exact Or.inl hPhi
    by_cases hRZ5 : RZ05 x (omega3 x) (omega4 x) ≤ 0
    · exact Or.inr (Or.inl hRZ5)
    by_cases hRZ6 : RZ06 x (omega3 x) (omega4 x) ≤ 0
    · exact Or.inr (Or.inr (Or.inl hRZ6))
    by_cases hr1 : 1 ≤ Yf x 3 2
    · exact Or.inr (Or.inr (Or.inr (Or.inl hr1)))
    by_cases hH5 : 0 ≤ Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hH5))))
    by_cases hf4 : 0 < ⟪F.N 4, b146⟫
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf4)))))
    by_cases hnt : T146Tie436 F b146
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hnt))))))
    push Not at hPhi hRZ5 hRZ6 hr1 hH5 hf4
    have C24 := T24.chamber24_of_hole hdom
    have hc1 : Yf x 4 2 < 1 := lt_of_le_of_lt hcr hr1
    have hXE1 : 0 ≤ X_E1 x := X_E1_nonneg_of_T246 F hb4 hb6 h1 f5
    have B : ResidueRWindow.Basis x := ⟨C.facts.hY0, C.facts.hY1, C.facts.hY2, C.facts.hY6⟩
    have hbU := ResidueRShape.bU_pos B C24.cham hT hK hpa hcr
    have hw1 : wv1 x b146 < 0 :=
      a296_thm2 F hdom.1 C24.cham hXE1 hRZ5 hRZ6 hH5 hbU hPhi hc1 hb14 hb16 h0
    have hn5 : ⟪F.N 5, b146⟫ < 0 :=
      TriView146.t146_n5_neg F hdom.1 hc1 hb14 hb16 h0 hb4 hb6 h1 f5
    have hw0 : 0 < wv0 x b146 := (wv0_pos_iff_f126_neg F b146).2 hn5
    have hD : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
      have := hCl.hD; rw [Dcls_eq C.facts] at this; exact this.le
    have hLex := t146_close_of_n4_nonpos F hdom hT C hK hpa hcr hr1 hD hXE1 hb14 hb16 h0 hw0 hw1 hf4 hnt
    exact False.elim (hnot (T24.EM.isRupert_of_lexAny F hLex))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl f7)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htie)))))))

/-- Narrowed `R0WedgeE1Neg` after A296 Thm 2 and A299 Thm 1 (`046 ≤ 0` at T146). -/
def R0WedgeE1Neg2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      ¬ CellK2 x → 0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → 0 ≤ Lam2 x →
      ¬ IsRupert (univ.image x) →
      0 ≤ ⟪x 0 - x 1, x 3 - x 6⟫ → 0 ≤ ⟪x 0 - x 4, x 3 - x 6⟫ →
      0 < ⟪x 2 - x 0, x 3 - x 6⟫ → 0 < ⟪x 3 - x 2, x 3 - x 6⟫ →
      (∀ q ∈ diagPairs, ⟪x (cI2 q.1) - x (cI2 q.2), rA x⟫ ≤ 0) →
      (∀ q ∈ diagPairs, 0 ≤ ⟪x (cI1 q.1) - x (cI1 q.2), V47 x⟫) →
      (∀ q ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ wBv_Y x) ⬝ᵥ (Yf x (cI1 q.1) - Yf x (cI1 q.2))) →
      ∀ (b246 b146 : ℝ³),
        ⟪x 4 - x 2, b246⟫ = 0 → ⟪x 6 - x 2, b246⟫ = 0 → 0 < ⟪x 1 - x 2, b246⟫ →
        ⟪x 4 - x 1, b146⟫ = 0 → ⟪x 6 - x 1, b146⟫ = 0 → 0 < ⟪x 0 - x 1, b146⟫ →
        (Phi x (omega3 x) (omega4 x) < 0 ∨
          RZ05 x (omega3 x) (omega4 x) ≤ 0 ∨
          RZ06 x (omega3 x) (omega4 x) ≤ 0 ∨
          1 ≤ Yf x 3 2 ∨
          0 ≤ Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1 ∨
          0 < ⟪F.N 4, b146⟫ ∨
          T146Tie436 F b146 ∨
          T246TieResid F b246) → False

/-- Reduction of `R0WedgeE1Neg` to `R0WedgeE1Neg2`. -/
theorem R0WedgeE1Neg_of_2 (h2 : R0WedgeE1Neg2) : R0WedgeE1Neg := by
  intro x F s t hdom hT h0' hD0 hK hLD hpa hL2 hnot f01 f04 f02 f23 hrA hV47 hwBv b246 hb4 hb6 h1 hdisj
  have C := tailCtx_of hdom hT
  obtain ⟨b146, hb14, hb16, h0⟩ := exists_perp146 C
  apply h2 x F s t hdom hT h0' hD0 hK hLD hpa hL2 hnot f01 f04 f02 f23 hrA hV47 hwBv b246 b146 hb4 hb6 h1 hb14 hb16 h0
  rcases hdisj with f5 | htie
  · by_cases hPhi : Phi x (omega3 x) (omega4 x) < 0
    · exact Or.inl hPhi
    by_cases hRZ5 : RZ05 x (omega3 x) (omega4 x) ≤ 0
    · exact Or.inr (Or.inl hRZ5)
    by_cases hRZ6 : RZ06 x (omega3 x) (omega4 x) ≤ 0
    · exact Or.inr (Or.inr (Or.inl hRZ6))
    by_cases hr1 : 1 ≤ Yf x 3 2
    · exact Or.inr (Or.inr (Or.inr (Or.inl hr1)))
    by_cases hH5 : 0 ≤ Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hH5))))
    by_cases hf4 : 0 < ⟪F.N 4, b146⟫
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf4)))))
    by_cases hnt : T146Tie436 F b146
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hnt))))))
    push Not at hPhi hRZ5 hRZ6 hr1 hH5 hf4
    have C24 := T24.chamber24_of_hole hdom
    have hD : Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) = 0 := by
      rw [← Dcls_eq C.facts, hD0]
    have hcr : Yf x 4 2 ≤ Yf x 3 2 := by
      have hp := C.facts.p30
      have hsub : Yf x 3 0 * (Yf x 3 2 - Yf x 4 2) = (Yf x 4 0 - Yf x 3 0) * (1 - Yf x 3 2) := by linarith
      have hrhs : 0 < (Yf x 4 0 - Yf x 3 0) * (1 - Yf x 3 2) := mul_pos (sub_pos.2 hpa) (sub_pos.2 hr1)
      by_contra hc; push Not at hc
      have hlhs : Yf x 3 0 * (Yf x 3 2 - Yf x 4 2) < 0 := mul_neg_of_pos_of_neg hp (sub_neg.2 hc)
      linarith
    have hc1 : Yf x 4 2 < 1 := lt_of_le_of_lt hcr hr1
    have hXE1 : 0 ≤ X_E1 x := X_E1_nonneg_of_T246 F hb4 hb6 h1 f5
    have B : ResidueRWindow.Basis x := ⟨C.facts.hY0, C.facts.hY1, C.facts.hY2, C.facts.hY6⟩
    have hbU := ResidueRShape.bU_pos B C24.cham hT hK hpa hcr
    have hw1 : wv1 x b146 < 0 :=
      a296_thm2 F hdom.1 C24.cham hXE1 hRZ5 hRZ6 hH5 hbU hPhi hc1 hb14 hb16 h0
    have hn5 : ⟪F.N 5, b146⟫ < 0 :=
      TriView146.t146_n5_neg F hdom.1 hc1 hb14 hb16 h0 hb4 hb6 h1 f5
    have hw0 : 0 < wv0 x b146 := (wv0_pos_iff_f126_neg F b146).2 hn5
    have hLex := t146_close_of_n4_nonpos F hdom hT C hK hpa hcr hr1 hD.ge hXE1 hb14 hb16 h0 hw0 hw1 hf4 hnt
    exact False.elim (hnot (T24.EM.isRupert_of_lexAny F hLex))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htie))))))

end Minimality.ResidueRT146c

