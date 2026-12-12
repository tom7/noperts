module

public import Minimality.TailR0Wedge
public import Minimality.RimCellClosed
public import Minimality.Q4Conic
public import Minimality.TailR0Cells
public import Minimality.TailCornerAP

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-!
# s590: zero-guard rows on R0 (Carbon A290, Families A and B)

Family B (cell `c0264 U2378 D045` = `TailR0Cells.I2`): the closure point `x2 - x1` fails D1
(`⟪x0 - x2, x2 - x1⟫ < 0` from OB1), so `¬ IsRupert` puts all four diagonal forms at
`rA = wA = (p, W, 0)` at `<= 0` (rows Q4_1..Q4_4 of A290).
Family A (cell `c0536 U1267 D348` = `TailR0Cells.I1`): `-V47` (`V47 = (q - 1) v_47`) is a closure
point and the cell is nonempty (tilt along `x2 - x4`), so the four diagonal forms at `V47` have one
weak sign (dichotomy; excluding the `<= 0` branch needs a strict point, open).
-/

namespace Minimality.TailR0Rows


open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell Minimality.Q4Conic
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailR0Wedge Minimality.T24.Corner Minimality.TailR0Cells Minimality.TailCornerAP
  Minimality.TailFlipFacet Minimality.TailLam2Split Minimality.TailClassA Minimality.TailClassALits Minimality.TailRowsC

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-! ### 0. Generic: a closure point with a tilt that breaks its ties gives a nonempty cell -/

theorem cellAt_of_tilt (F : S0xFac 9 s0x_S24 x) {U Dn : Finset (Fin 9)} {g d : ℝ³}
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, g⟫ ∨ (⟪F.N t, g⟫ = 0 ∧ 0 < ⟪F.N t, d⟫))
    (hD : ∀ t ∈ Dn, ⟪F.N t, g⟫ < 0 ∨ (⟪F.N t, g⟫ = 0 ∧ ⟪F.N t, d⟫ < 0)) :
    ∃ a : ℝ³, CellAt F U Dn a := by
  have efun : ∀ N : ℝ³, Continuous (fun ε : ℝ => ⟪N, g + ε • d⟫) := fun N => by
    simp only [inner_add_right, inner_smul_right]
    fun_prop
  have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ t ∈ U, 0 < ⟪F.N t, g + ε • d⟫ := by
    rw [Filter.eventually_all_finset]
    intro t ht
    rcases hU t ht with h | ⟨h0, hd⟩
    · exact continuousWithinAt_const.eventually_lt
        (efun (F.N t)).continuousAt.continuousWithinAt (by simpa using h)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [inner_add_right, inner_smul_right, h0, zero_add]
      exact mul_pos hε hd
  have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ t ∈ Dn, ⟪F.N t, g + ε • d⟫ < 0 := by
    rw [Filter.eventually_all_finset]
    intro t ht
    rcases hD t ht with h | ⟨h0, hd⟩
    · exact (efun (F.N t)).continuousAt.continuousWithinAt.eventually_lt
        continuousWithinAt_const (by simpa using h)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [inner_add_right, inner_smul_right, h0, zero_add]
      exact mul_neg_of_pos_of_neg hε hd
  obtain ⟨ε, hε1, hε2⟩ := (h1.and h2).exists
  exact ⟨g + ε • d, hε1, hε2⟩

/-! ### 1. Scalar facts on R0 -/

/-- `e1 = a q - b p > 0` (from `b <= q`, i.e. `¬ FacetCellF`, and `p < a`). -/
theorem e1_pos (C : TailCtx x F s t) (hp : Yf x 3 0 < Yf x 4 0) :
    0 < Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0 := by
  have hbq := TailK2Final.bq_le_of_not_facetCell F C.hnf
  have H : Facts (Yf x) s t := C.facts
  nlinarith [mul_nonneg H.p30.le (sub_nonneg.2 hbq),
    mul_pos (by linarith [C.hq1] : (0 : ℝ) < Yf x 3 1) (sub_pos.2 hp)]

/-- Facet 8 is vertical on R0: `⟪N8, x2 - x1⟫ = 0` (A290 R0-2). -/
theorem n8_x21 (C : TailCtx x F s t) (hp : Yf x 3 0 < Yf x 4 0) (hD : Dcls x = 0) :
    ⟪F.N 8, x 2 - x 1⟫ = 0 := by
  have H : Facts (Yf x) s t := C.facts
  have hD0 : Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) = 0 := by
    rwa [Dcls_eq H] at hD
  have ev3 := fac_eval_Yf F 8 3
  have ev4 := fac_eval_Yf F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at ev3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at ev4
  have key : (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0) * (F.f 8 (x 2) - F.f 8 (x 1)) = 0 := by
    linear_combination (-Yf x 4 0) * ev3 + (Yf x 3 0) * ev4 + (-F.f 8 (x 1)) * hD0
  rw [F.inner_sub]
  exact (mul_eq_zero.1 key).resolve_left (e1_pos C hp).ne'

/-- `⟪N3, x2 - x1⟫ > 0` on R0 (A290 R0-3: `e1 (a1 - a2) = (a - p) a6`). -/
theorem n3_x21 (C : TailCtx x F s t) (hp : Yf x 3 0 < Yf x 4 0) (hD : Dcls x = 0) :
    0 < ⟪F.N 3, x 2 - x 1⟫ := by
  have H : Facts (Yf x) s t := C.facts
  have hD0 : Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) = 0 := by
    rwa [Dcls_eq H] at hD
  have ev3 := fac_eval_Yf F 3 3
  have ev4 := fac_eval_Yf F 3 4
  rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at ev3
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at ev4
  have key : (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0) * (F.f 3 (x 2) - F.f 3 (x 1)) =
      (Yf x 4 0 - Yf x 3 0) * (-F.f 3 (x 6)) := by
    linear_combination (-Yf x 4 0) * ev3 + (Yf x 3 0) * ev4 +
      (F.f 3 (x 6) - F.f 3 (x 1)) * hD0
  have h6 := F.neg 3 6 (by decide)
  have hr : 0 < (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0) * (F.f 3 (x 2) - F.f 3 (x 1)) := by
    rw [key]; exact mul_pos (sub_pos.2 hp) (by linarith)
  rw [F.inner_sub]
  exact (pos_iff_pos_of_mul_pos hr).1 (e1_pos C hp)

/-- `b ⟪N4, x2 - x1⟫ = (1 - a - c) (-f4(x1))`, so `⟪N4, x2 - x1⟫ < 0`. -/
theorem n4_x21 (C : TailCtx x F s t) : ⟪F.N 4, x 2 - x 1⟫ < 0 := by
  have H : Facts (Yf x) s t := C.facts
  have ev4 := fac_eval_Yf F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev4
  have key : Yf x 4 1 * (F.f 4 (x 2) - F.f 4 (x 1)) =
      (1 - Yf x 4 0 - Yf x 4 2) * (-F.f 4 (x 1)) := by
    linear_combination (-1 : ℝ) * ev4
  have h1 := F.neg 4 1 (by decide)
  have hneg : Yf x 4 1 * (F.f 4 (x 2) - F.f 4 (x 1)) < 0 := by
    rw [key]; exact mul_neg_of_neg_of_pos (by linarith [C.hA4]) (by linarith)
  rw [F.inner_sub]
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg H.p41.le hc]

/-! ### 2. Family B: the four Q4 rows of `c0264` at `wA = rA` -/

theorem cellLe_I2_x21 (C : TailCtx x F s t) (hp : Yf x 3 0 < Yf x 4 0) (hD : Dcls x = 0) :
    CellLe F U_I2 Dn_I2 (x 2 - x 1) := by
  have h3 := n3_x21 C hp hD
  have h8 := n8_x21 C hp hD
  have h4 := n4_x21 C
  have h2 : 0 < ⟪F.N 2, x 2 - x 1⟫ := by
    rw [F.inner_sub, F.zero 2 2 (by decide)]; linarith [F.neg 2 1 (by decide)]
  have h7 : 0 < ⟪F.N 7, x 2 - x 1⟫ := by
    rw [F.inner_sub, F.zero 7 2 (by decide)]; linarith [F.neg 7 1 (by decide)]
  have h0 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]; ring
  have h5 : ⟪F.N 5, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide)]; ring
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · simp only [U_I2, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> linarith
  · simp only [Dn_I2, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> linarith

/-- D1 fails at `x2 - x1` (OB1 `G01 <= 0`, `G11 > 0`). -/
theorem d1_fail_x21 (C : TailCtx x F s t) : ⟪x 0 - x 2, x 2 - x 1⟫ < 0 := by
  have h01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := by
    have := C.hGo 0 1 (by decide)
    simpa [CoverOB1.frameGram] using this
  have hne : x 2 - x 1 ≠ 0 := sub_ne_zero.2 ((inj_of_fac24 F).ne (by decide))
  have hpos : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 hne
  have e : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  rw [e, inner_sub_left]
  linarith

/-- **Family B (A290 Section 4).**  On R0, `¬ IsRupert` puts every diagonal form of `c0264` at
`rA = wA = (p, q + r - 1, 0)` at `<= 0`. -/
theorem q4_I2_rows (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hp : Yf x 3 0 < Yf x 4 0)
    (hD : Dcls x = 0) (hnot : ¬ IsRupert (univ.image x)) :
    ∀ q ∈ diagPairs, ⟪x (cI2 q.1) - x (cI2 q.2), rA x⟫ ≤ 0 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := rA_tilt_cellAt_I2 C hr1
  have hn : ∃ q ∈ diagPairs, ⟪x (cI2 q.1) - x (cI2 q.2), x 2 - x 1⟫ < 0 :=
    ⟨(0, 1), by decide, by
      have e0 : cI2 0 = 0 := rfl
      have e1 : cI2 1 = 2 := rfl
      simp only [e0, e1]; exact d1_fail_x21 C⟩
  exact hnot (isRupert_of_closedCell_q4 F (inj_of_fac24 F) inj_cI2 cyc_I2 ha
    (cellLe_I2_x21 C hp hD) (rA_cellLe_I2 C hr1).1 hn h)

/-- Row Q4_2 of A290: `0 <= ⟪x4 - x0, wA⟫`. -/
theorem q4_2 (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hp : Yf x 3 0 < Yf x 4 0)
    (hD : Dcls x = 0) (hnot : ¬ IsRupert (univ.image x)) : 0 ≤ ⟪x 4 - x 0, rA x⟫ := by
  have h := q4_I2_rows C hr1 hp hD hnot (0, 3) (by decide)
  have e0 : cI2 0 = 0 := rfl
  have e3 : cI2 3 = 4 := rfl
  simp only [e0, e3] at h
  have e : x 4 - x 0 = -(x 0 - x 4) := by abel
  rw [e, inner_neg_left]; linarith

/-! ### 3. Family A: the ray `v_47` of `c0536` -/

noncomputable def wB (x : Fin 7 → ℝ³) : ℝ³ := (x 3 - x 6) + (Yf x 3 1) • (x 6 - x 2)

noncomputable def K4 (x : Fin 7 → ℝ³) : ℝ :=
  (Yf x 3 1 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 0 + Yf x 3 2)

noncomputable def B47 (x : Fin 7 → ℝ³) : ℝ :=
  Yf x 4 1 * (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1)

/-- `V47 = (q - 1) v_47 = b (p + W) (x3 - x2) + <N4, x2 - x3> wBv` (A290 Section 3A). -/
noncomputable def V47 (x : Fin 7 → ℝ³) : ℝ³ := B47 x • (x 3 - x 2) + K4 x • wB x

theorem K4_pos (C : TailCtx x F s t) : 0 < K4 x := by
  have H : Facts (Yf x) s t := C.facts
  have ev3 := fac_eval_Yf F 4 3
  have ev4 := fac_eval_Yf F 4 4
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev3
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev4
  have hE := C.hE
  rw [F.inner_sub] at hE
  have key : Yf x 4 1 * (F.f 4 (x 2) - F.f 4 (x 3)) = K4 x * (-F.f 4 (x 1)) := by
    unfold K4
    linear_combination (-Yf x 4 1) * ev3 + (Yf x 3 1 - 1) * ev4
  have h1 := F.neg 4 1 (by decide)
  have hpos : 0 < K4 x * (-F.f 4 (x 1)) := by rw [← key]; exact mul_pos H.p41 hE
  exact (pos_iff_pos_of_mul_pos hpos).2 (by linarith)

theorem B47_pos (C : TailCtx x F s t) : 0 < B47 x := by
  have H : Facts (Yf x) s t := C.facts
  unfold B47
  exact mul_pos H.p41 (by linarith [H.p30, H.p32, C.hq1])

/-- Facet 3 bridge: `aD2 f3(x6) = aD6 f3(x2)` (both are multiples of the cofactor normal). -/
theorem f3_bridge (C : TailCtx x F s t) :
    aD (Yf x) 2 * F.f 3 (x 6) = aD (Yf x) 6 * F.f 3 (x 2) := by
  have H : Facts (Yf x) s t := C.facts
  have ev4 := fac_eval_Yf F 3 4
  have ev5 := fac_eval_Yf F 3 5
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at ev4
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at ev5
  simp only [aD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
  simp
  linear_combination (-(Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1)) * ev4 +
    (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) * ev5

theorem n3_wB (C : TailCtx x F s t) (hL : 0 ≤ LamD (Yf x)) : 0 ≤ ⟪F.N 3, wB x⟫ := by
  have H : Facts (Yf x) s t := C.facts
  have hb := f3_bridge C
  have ha2 : 0 < aD (Yf x) 2 := H.a2
  have e : aD (Yf x) 2 * ⟪F.N 3, wB x⟫ = (-F.f 3 (x 2)) * LamD (Yf x) := by
    simp only [wB, inner_add_right, inner_smul_right, F.inner_sub, F.zero 3 3 (by decide), LamD]
    linear_combination (Yf x 3 1 - 1) * hb
  have h2 := F.neg 3 2 (by decide)
  have : 0 ≤ aD (Yf x) 2 * ⟪F.N 3, wB x⟫ := by rw [e]; exact mul_nonneg (by linarith) hL
  by_contra hc
  push Not at hc
  nlinarith [mul_neg_of_pos_of_neg ha2 hc]

theorem v47_facets (C : TailCtx x F s t) (hL : 0 ≤ LamD (Yf x)) :
    ⟪F.N 1, V47 x⟫ < 0 ∧ ⟪F.N 2, V47 x⟫ < 0 ∧ ⟪F.N 6, V47 x⟫ < 0 ∧ ⟪F.N 7, V47 x⟫ = 0 ∧
      0 < ⟪F.N 3, V47 x⟫ ∧ ⟪F.N 4, V47 x⟫ = 0 ∧ 0 < ⟪F.N 8, V47 x⟫ := by
  have H : Facts (Yf x) s t := C.facts
  have hK := K4_pos C
  have hB := B47_pos C
  have hq := C.hq1
  -- facet 1
  have f1 : ⟪F.N 1, V47 x⟫ < 0 := by
    have ev3 := fac_eval_Yf F 1 3
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at ev3
    have e : ⟪F.N 1, V47 x⟫ = B47 x * (Yf x 3 1 - 1) * F.f 1 (x 2) := by
      simp only [V47, wB, inner_add_right, inner_smul_right, F.inner_sub,
        F.zero 1 6 (by decide)]
      linear_combination (B47 x + K4 x) * ev3
    rw [e]
    exact mul_neg_of_pos_of_neg (mul_pos hB (by linarith)) (F.neg 1 2 (by decide))
  -- facet 2
  have f2 : ⟪F.N 2, V47 x⟫ < 0 := by
    have e : ⟪F.N 2, V47 x⟫ = B47 x * F.f 2 (x 3) +
        K4 x * (F.f 2 (x 3) + (Yf x 3 1 - 1) * F.f 2 (x 6)) := by
      simp only [V47, wB, inner_add_right, inner_smul_right, F.inner_sub,
        F.zero 2 2 (by decide)]
      ring
    rw [e]
    have a3 := F.neg 2 3 (by decide)
    have a6 := F.neg 2 6 (by decide)
    nlinarith [mul_neg_of_pos_of_neg hB a3, mul_neg_of_pos_of_neg hK a3,
      mul_neg_of_pos_of_neg (mul_pos hK (by linarith : (0:ℝ) < Yf x 3 1 - 1)) a6]
  -- facet 6
  have f6 : ⟪F.N 6, V47 x⟫ < 0 := by
    have e : ⟪F.N 6, V47 x⟫ = K4 x * (Yf x 3 1 - 1) * F.f 6 (x 6) := by
      simp only [V47, wB, inner_add_right, inner_smul_right, F.inner_sub,
        F.zero 6 2 (by decide), F.zero 6 3 (by decide)]
      ring
    rw [e]
    exact mul_neg_of_pos_of_neg (mul_pos hK (by linarith)) (F.neg 6 6 (by decide))
  -- facet 7
  have f7 : ⟪F.N 7, V47 x⟫ = 0 := by
    simp only [V47, wB, inner_add_right, inner_smul_right, F.inner_sub,
      F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
    ring
  -- facet 8
  have f8 : 0 < ⟪F.N 8, V47 x⟫ := by
    have e : ⟪F.N 8, V47 x⟫ = (B47 x + K4 x * Yf x 3 1) * (-F.f 8 (x 2)) := by
      simp only [V47, wB, inner_add_right, inner_smul_right, F.inner_sub,
        F.zero 8 3 (by decide), F.zero 8 6 (by decide)]
      ring
    rw [e]
    exact mul_pos (by nlinarith) (by linarith [F.neg 8 2 (by decide)])
  -- facet 3
  have f3 : 0 < ⟪F.N 3, V47 x⟫ := by
    have hw := n3_wB C hL
    have e : ⟪F.N 3, V47 x⟫ = B47 x * (-F.f 3 (x 2)) + K4 x * ⟪F.N 3, wB x⟫ := by
      simp only [V47, inner_add_right, inner_smul_right, F.inner_sub, F.zero 3 3 (by decide)]
      ring
    rw [e]
    nlinarith [mul_pos hB (by linarith [F.neg 3 2 (by decide)] : (0:ℝ) < -F.f 3 (x 2)),
      mul_nonneg hK.le hw]
  -- facet 4
  have f4 : ⟪F.N 4, V47 x⟫ = 0 := by
    have ev3 := fac_eval_Yf F 4 3
    have ev4 := fac_eval_Yf F 4 4
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev3
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev4
    have e : Yf x 4 1 * ⟪F.N 4, V47 x⟫ = 0 := by
      simp only [V47, wB, B47, K4, inner_add_right, inner_smul_right, F.inner_sub,
        F.zero 4 6 (by decide)]
      linear_combination
        (Yf x 4 1 * (Yf x 4 1 * (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) +
          ((Yf x 3 1 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 0 + Yf x 3 2)))) * ev3 +
        (-(Yf x 4 1 * (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1)) * (Yf x 3 1 - 1)) * ev4
    exact (mul_eq_zero.1 e).resolve_left H.p41.ne'
  exact ⟨f1, f2, f6, f7, f3, f4, f8⟩

theorem cellLe_I1_v47 (C : TailCtx x F s t) (hL : 0 ≤ LamD (Yf x)) :
    CellLe F U_I1 Dn_I1 (-V47 x) := by
  obtain ⟨f1, f2, f6, f7, f3, f4, f8⟩ := v47_facets C hL
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · simp only [U_I1, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> rw [inner_neg_right] <;> linarith
  · simp only [Dn_I1, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> rw [inner_neg_right] <;> linarith

theorem cellAt_I1 (C : TailCtx x F s t) (hL : 0 ≤ LamD (Yf x)) :
    ∃ a : ℝ³, CellAt F U_I1 Dn_I1 a := by
  obtain ⟨f1, f2, f6, f7, f3, f4, f8⟩ := v47_facets C hL
  have d7 : 0 < ⟪F.N 7, x 2 - x 4⟫ := by
    rw [F.inner_sub, F.zero 7 2 (by decide)]; linarith [F.neg 7 4 (by decide)]
  have d4 : ⟪F.N 4, x 2 - x 4⟫ < 0 := by
    rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith [F.neg 4 2 (by decide)]
  refine cellAt_of_tilt F (g := -V47 x) (d := x 2 - x 4) (fun t ht => ?_) (fun t ht => ?_)
  · simp only [U_I1, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp only [inner_neg_right]
    · left; linarith
    · left; linarith
    · left; linarith
    · right; exact ⟨by rw [f7]; ring, d7⟩
  · simp only [Dn_I1, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp only [inner_neg_right]
    · left; linarith
    · right; exact ⟨by rw [f4]; ring, d4⟩
    · left; linarith

/-- **Family A (A290 Section 3A), dichotomy form.**  On R0 with `LamD >= 0`, `¬ IsRupert` gives
one weak sign for all four diagonal forms of `c0536` at `V47 = (q - 1) v_47`. -/
theorem r47_dichotomy (C : TailCtx x F s t) (hL : 0 ≤ LamD (Yf x))
    (hnot : ¬ IsRupert (univ.image x)) :
    (∀ q ∈ diagPairs, 0 ≤ ⟪x (cI1 q.1) - x (cI1 q.2), V47 x⟫) ∨
      (∀ q ∈ diagPairs, ⟪x (cI1 q.1) - x (cI1 q.2), V47 x⟫ ≤ 0) := by
  obtain ⟨a, ha⟩ := cellAt_I1 C hL
  have hg := cellLe_I1_v47 C hL
  rcases q4_diag_dichotomy_of_not_rupert F inj_cI1 cyc_I1 ha hg hg hnot with h | h
  · right; intro q hq; have := h q hq; rw [inner_neg_right] at this; linarith
  · left; intro q hq; have := h q hq; rw [inner_neg_right] at this; linarith

/-- **Family A (A290 Section 3A), rows.**  On R0 (`0 <= LamD`), `¬ IsRupert` gives all four
diagonal forms of `c0536` at `V47 = (q - 1) v_47` `>= 0` (R_47_05, R_47_06, R_47_35, R_47_36).
The strict point is `-wBv` (HT202 conic, `wBv_pos_conic_I1`); the cell point is our tilt of
`-V47`, valid for `LamD = 0` too. -/
theorem r47_rows (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hD : Dcls x = 0)
    (hL : 0 ≤ LamD (Yf x)) (hnot : ¬ IsRupert (univ.image x)) :
    ∀ q ∈ diagPairs, 0 ≤ ⟪x (cI1 q.1) - x (cI1 q.2), V47 x⟫ := by
  obtain ⟨a, ha⟩ := cellAt_I1 C hL
  have hg := (wBv_cellLe_I1 C hr1 hL).1
  obtain ⟨q, hq, hq'⟩ := wBv_pos_conic_I1 C hr1 hD hL
  have hneg : ∃ p ∈ diagPairs, ⟪x (cI1 p.1) - x (cI1 p.2), -wBv x⟫ < 0 :=
    ⟨q, hq, by rw [inner_neg_right]; linarith⟩
  intro p hp
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_closedCell_q4 F (inj_of_fac24 F) inj_cI1 cyc_I1 ha hg
    (cellLe_I1_v47 C hL) hneg ⟨p, hp, by rw [inner_neg_right]; linarith⟩)

/-- HT202's `c0536` rows at `wBv` without its `0 < LamD` guard (cell point from `cellAt_I1`). -/
theorem c0536_wBv_rows (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hD : Dcls x = 0)
    (hL : 0 ≤ LamD (Yf x)) (hnot : ¬ IsRupert (univ.image x)) :
    ∀ p ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ wBv_Y x) ⬝ᵥ (Yf x (cI1 p.1) - Yf x (cI1 p.2)) := by
  obtain ⟨a, ha⟩ := cellAt_I1 C hL
  exact tailCornerAP_c0536_of_cellAt C hr1 hD hL ha hnot

/-! ### 4. The named gap -/

/-- `R0Wedge` with the Family A / B rows as extra hypotheses (what is left open). -/
def R0WedgeGap : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      ¬ CellK2 x → 0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → 0 ≤ Lam2 x →
      ¬ IsRupert (univ.image x) →
      0 ≤ ⟪x 0 - x 1, x 3 - x 6⟫ → 0 ≤ ⟪x 0 - x 4, x 3 - x 6⟫ →
      0 < ⟪x 2 - x 0, x 3 - x 6⟫ → 0 < ⟪x 3 - x 2, x 3 - x 6⟫ →
      (∀ q ∈ diagPairs, ⟪x (cI2 q.1) - x (cI2 q.2), rA x⟫ ≤ 0) →
      (∀ q ∈ diagPairs, 0 ≤ ⟪x (cI1 q.1) - x (cI1 q.2), V47 x⟫) →
      (∀ q ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ wBv_Y x) ⬝ᵥ (Yf x (cI1 q.1) - Yf x (cI1 q.2))) → False

theorem r0Wedge_of_gap (h : R0WedgeGap) : R0Wedge := by
  intro x F s t hdom hT h0 hD hK hL hp hL2 hnot f01 f04 f02 f23
  have C := tailCtx_of hdom hT
  have hr1 : Yf x 3 2 < 1 := (facA_iff F).1 h0
  exact h x F s t hdom hT h0 hD hK hL hp hL2 hnot f01 f04 f02 f23
    (q4_I2_rows C hr1 hp hD hnot) (r47_rows C hr1 hD hL hnot) (c0536_wBv_rows C hr1 hD hL hnot)

end Minimality.TailR0Rows
