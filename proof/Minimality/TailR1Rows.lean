module

public import Minimality.TailNegSides
public import Minimality.TailR0Rows

/-!
# S611: the `I2 = c0264 U2378 D045` negative half at `w = x3 - x6` on the facet stratum `r = 1`

`r = Yf x 3 2 = 1` is `⟨N0, x3 - x6⟩ = 0` (`r_one_iff`).  No `W63Tie` is used.  Pure PD (no OB1) for `i2_neg_r1`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.TailR1Rows

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell Minimality.Q4Conic
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailR0Wedge Minimality.TailR0Cells Minimality.T24.Corner
  Minimality.CoverOB1.K836Cell Minimality.TailR0Rows

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- `⟨N0, x3 - x6⟩ = (r - 1) f0(x6)`, so the tie is `r = 1`. -/
theorem r_one_iff : ⟪F.N 0, x 3 - x 6⟫ = 0 ↔ Yf x 3 2 = 1 := by
  have ev := fac_eval_Yf F 0 3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at ev
  have h6 := F.neg 0 6 (by decide)
  rw [F.inner_sub]
  constructor
  · intro h
    have : (Yf x 3 2 - 1) * F.f 0 (x 6) = 0 := by linarith
    have h2 := (mul_eq_zero.1 this).resolve_right h6.ne
    linarith
  · intro h
    rw [h] at ev
    linarith

/-- Any form at `v` in terms of the three frame inner products. -/
theorem inner_Yf (hE : (frameE x 1 0 2 6).det ≠ 0) (i j : Fin 7) (v : ℝ³) :
    ⟪x i - x j, v⟫ = (Yf x i 0 - Yf x j 0) * ⟪x 0 - x 1, v⟫ +
      (Yf x i 1 - Yf x j 1) * ⟪x 2 - x 1, v⟫ + (Yf x i 2 - Yf x j 2) * ⟪x 6 - x 1, v⟫ := by
  have hi : ∀ k, x k - x 1 = emb (frameE x 1 0 2 6) (Yf x k) := fun k => by
    rw [sub_eq_iff_eq_add']
    exact frame_eq x 1 0 2 6 hE k
  have hsub : x i - x j = (x i - x 1) - (x j - x 1) := by abel
  rw [hsub, hi i, hi j, emb_frameE_eq, emb_frameE_eq]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
  ring

theorem w_inner_signs (C : TailCtx x F s t) (hr : Yf x 3 2 = 1) :
    ⟪F.N 0, x 3 - x 6⟫ = 0 ∧ ⟪F.N 7, x 3 - x 6⟫ = 0 ∧ ⟪F.N 8, x 3 - x 6⟫ = 0 ∧
      0 < ⟪F.N 2, x 3 - x 6⟫ ∧ 0 < ⟪F.N 3, x 3 - x 6⟫ ∧
      ⟪F.N 4, x 3 - x 6⟫ < 0 ∧ ⟪F.N 5, x 3 - x 6⟫ < 0 := by
  have H : Facts (Yf x) s t := C.facts
  have n0 : ⟪F.N 0, x 3 - x 6⟫ = 0 := r_one_iff.2 hr
  have n7 : ⟪F.N 7, x 3 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 6 (by decide)]; ring
  have n8 : ⟪F.N 8, x 3 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]; ring
  have n3 : 0 < ⟪F.N 3, x 3 - x 6⟫ := by
    rw [F.inner_sub, F.zero 3 3 (by decide)]
    linarith [F.neg 3 6 (by decide)]
  have n4 : ⟪F.N 4, x 3 - x 6⟫ < 0 := by
    have hE : 0 < ⟪F.N 4, x 2 - x 3⟫ := C.hE
    rw [F.inner_sub] at hE ⊢
    rw [F.zero 4 6 (by decide)]
    linarith [F.neg 4 2 (by decide)]
  have n5 : ⟪F.N 5, x 3 - x 6⟫ < 0 := by
    have ev := fac_eval_Yf F 5 3
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at ev
    rw [F.inner_sub, F.zero 5 6 (by decide)]
    nlinarith [mul_neg_of_pos_of_neg H.p30 (F.neg 5 0 (by decide))]
  have n2 : 0 < ⟪F.N 2, x 3 - x 6⟫ := by
    have ev := fac_eval_Yf F 2 3
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), hr] at ev
    rw [F.inner_sub]
    nlinarith [mul_pos (add_pos H.p30 H.p31) (neg_pos.2 (F.neg 2 1 (by decide)))]
  exact ⟨n0, n7, n8, n2, n3, n4, n5⟩

/-- **(L1)** `w = x3 - x6` is in the closed cell of `I2`. -/
theorem w_cellLe_I2_r1 (C : TailCtx x F s t) (hr : Yf x 3 2 = 1) :
    CellLe F U_I2 Dn_I2 (x 3 - x 6) := by
  obtain ⟨n0, n7, n8, n2, n3, n4, n5⟩ := w_inner_signs C hr
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · simp only [U_I2, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> linarith
  · simp only [Dn_I2, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> linarith

/-- Nonemptiness of the `I2` cell near `w`, tilting along `x6 - x0`. -/
theorem w_cellAt_I2_r1 (C : TailCtx x F s t) (hr : Yf x 3 2 = 1) :
    ∃ a : ℝ³, CellAt F U_I2 Dn_I2 a := by
  obtain ⟨n0, n7, n8, n2, n3, n4, n5⟩ := w_inner_signs C hr
  have hd0 : ⟪F.N 0, x 6 - x 0⟫ < 0 := by
    rw [F.inner_sub 0 6 0, F.zero 0 0 (by decide), sub_zero]
    exact F.neg 0 6 (by decide)
  have hd7 : 0 < ⟪F.N 7, x 6 - x 0⟫ := by
    rw [F.inner_sub 7 6 0, F.zero 7 6 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 7 0 (by decide))
  have hd8 : 0 < ⟪F.N 8, x 6 - x 0⟫ := by
    rw [F.inner_sub 8 6 0, F.zero 8 6 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 8 0 (by decide))
  refine cellAt_of_tilt F (g := x 3 - x 6) (d := x 6 - x 0) (fun k hk => ?_) (fun k hk => ?_)
  · simp only [U_I2, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact Or.inl n2
    · exact Or.inl n3
    · exact Or.inr ⟨n7, hd7⟩
    · exact Or.inr ⟨n8, hd8⟩
  · simp only [Dn_I2, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact Or.inr ⟨n0, hd0⟩
    · exact Or.inl n4
    · exact Or.inl n5

/-- The two orientation facts of the ring identities, in the frame coordinates. -/
theorem alpha_pos (C : TailCtx x F s t) (hr : Yf x 3 2 = 1) :
    0 < Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0 - Yf x 3 1 * (1 - Yf x 4 2) := by
  have H : Facts (Yf x) s t := C.facts
  have hc := Minimality.NoCell24.coords_of_facts H
  have e1 : Yf x 3 0 = 1 + s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) := hc.1
  have e2 : Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := hc.2.1
  have e3 : Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := hc.2.2
  have a6 := H.a6
  have hr' : s * Yf x 4 2 + t * Yf x 5 2 = 1 := by rw [← e3]; exact hr
  have hb : Yf x 4 1 * (s * Yf x 4 2 + t * Yf x 5 2) = Yf x 4 1 := by rw [hr']; ring
  obtain ⟨hY0, hY1, hY2, hY6, -⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, hY0, hY6] at a6
  rw [e1, e2]
  nlinarith [mul_pos C.ht a6]

theorem alpha'_pos (C : TailCtx x F s t) (hr : Yf x 3 2 = 1) :
    0 < Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * (Yf x 4 1 + Yf x 4 2 - 1) := by
  have H : Facts (Yf x) s t := C.facts
  have e2 := H.e2
  obtain ⟨hY0, hY1, hY2, hY6, -⟩ := H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, hY2, hY6, hr] at e2
  nlinarith [e2]

/-- **(L2)** the negative half at `w`, PD only (no OB1): some `I2` rim form at `w` is `< 0`. -/
theorem i2_neg_r1 (C : TailCtx x F s t) (hr : Yf x 3 2 = 1) :
    CellLe F U_I2 Dn_I2 (x 3 - x 6) ∧
      ∃ p ∈ diagPairs, ⟪x (cI2 p.1) - x (cI2 p.2), x 3 - x 6⟫ < 0 := by
  refine ⟨w_cellLe_I2_r1 C hr, ?_⟩
  have H : Facts (Yf x) s t := C.facts
  have hE := frameE_det_ne_of_fac F
  have y00 : Yf x 0 0 = 1 := by simp [H.hY0]
  have y01 : Yf x 0 1 = 0 := by simp [H.hY0]
  have y02 : Yf x 0 2 = 0 := by simp [H.hY0]
  have y20 : Yf x 2 0 = 0 := by simp [H.hY2]
  have y21 : Yf x 2 1 = 1 := by simp [H.hY2]
  have y22 : Yf x 2 2 = 0 := by simp [H.hY2]
  have y60 : Yf x 6 0 = 0 := by simp [H.hY6]
  have y61 : Yf x 6 1 = 0 := by simp [H.hY6]
  have y62 : Yf x 6 2 = 1 := by simp [H.hY6]
  set w : ℝ³ := x 3 - x 6 with hw
  set A0 := ⟪x 0 - x 1, w⟫ with hA0
  set A1 := ⟪x 2 - x 1, w⟫ with hA1
  set A2 := ⟪x 6 - x 1, w⟫ with hA2
  set p := Yf x 3 0 with hp
  set q := Yf x 3 1 with hq
  set a := Yf x 4 0 with ha
  set b := Yf x 4 1 with hb
  set c := Yf x 4 2 with hc
  have f02 : ⟪x 0 - x 2, w⟫ = A0 - A1 := by
    rw [inner_Yf hE]; simp only [y00, y01, y02, y20, y21, y22]; ring
  have f04 : ⟪x 0 - x 4, w⟫ = (1 - a) * A0 - b * A1 - c * A2 := by
    rw [inner_Yf hE]; simp only [y00, y01, y02]; ring
  have f64 : ⟪x 6 - x 4, w⟫ = -a * A0 - b * A1 + (1 - c) * A2 := by
    rw [inner_Yf hE]; simp only [y60, y61, y62]; ring
  have f62 : ⟪x 6 - x 2, w⟫ = A2 - A1 := by
    rw [inner_Yf hE]; simp only [y60, y61, y62, y20, y21, y22]; ring
  have fww : ⟪w, w⟫ = p * A0 + q * A1 := by
    rw [hw, inner_Yf hE]; simp only [y60, y61, y62, hr]; ring
  have hne : w ≠ 0 := sub_ne_zero.2 (fun h => absurd (inj_of_fac24 F h) (by decide))
  have hN : 0 < ⟪w, w⟫ := real_inner_self_pos.2 hne
  have hD : 0 < a + b + c - 1 := by linarith [C.hA4, H.p41]
  have hα := alpha_pos C hr
  have hα' := alpha'_pos C hr
  have hp0 := H.p30
  have hq0 := H.p31
  by_contra hcon
  push Not at hcon
  have h01 := hcon (0, 1) (by decide)
  have h03 := hcon (0, 3) (by decide)
  have h21 := hcon (2, 1) (by decide)
  have h23 := hcon (2, 3) (by decide)
  have e0 : cI2 0 = 0 := rfl
  have e1 : cI2 1 = 2 := rfl
  have e2 : cI2 2 = 6 := rfl
  have e3 : cI2 3 = 4 := rfl
  simp only [e0, e1, e2, e3] at h01 h03 h21 h23
  rw [f02] at h01
  rw [f04] at h03
  rw [f62] at h21
  rw [f64] at h23
  rcases le_total c 1 with hc1 | hc1
  · have key : (a + b + c - 1) * (p * A0 + q * A1) =
        -((a * q - b * p - q * (1 - c)) * (A0 - A1) +
          (1 - c) * (p + q) * ((1 - a) * A0 - b * A1 - c * A2) +
          c * (p + q) * (-a * A0 - b * A1 + (1 - c) * A2)) := by ring
    have hα1 : 0 ≤ a * q - b * p - q * (1 - c) := by nlinarith [hα]
    nlinarith [mul_nonneg hα1 h01, mul_nonneg (mul_nonneg (sub_nonneg.2 hc1) (add_pos hp0 hq0).le) h03,
      mul_nonneg (mul_nonneg (by linarith [H.p42] : (0 : ℝ) ≤ c) (add_pos hp0 hq0).le) h23,
      mul_pos hD hN]
  · have key : (a + b + c - 1) * (p * A0 + q * A1) =
        -((a * q - p * (b + c - 1)) * (A0 - A1) +
          (c - 1) * (p + q) * (A2 - A1) +
          (p + q) * (-a * A0 - b * A1 + (1 - c) * A2)) := by ring
    nlinarith [mul_nonneg hα'.le h01, mul_nonneg (mul_nonneg (sub_nonneg.2 hc1) (add_pos hp0 hq0).le) h21,
      mul_nonneg (add_pos hp0 hq0).le h23, mul_pos hD hN]

/-- **(L3)** under `¬ IsRupert`, every `I2` rim form at `w` is `<= 0`. -/
theorem i2_rows_r1 (C : TailCtx x F s t) (hr : Yf x 3 2 = 1) (hnot : ¬ IsRupert (univ.image x)) :
    ∀ p ∈ diagPairs, ⟪x (cI2 p.1) - x (cI2 p.2), x 3 - x 6⟫ ≤ 0 := by
  by_contra h
  push Not at h
  obtain ⟨q, hq, hlt⟩ := h
  obtain ⟨hcl, hn⟩ := i2_neg_r1 C hr
  obtain ⟨a, ha⟩ := w_cellAt_I2_r1 C hr
  exact hnot (isRupert_of_closedCell_q4 F (inj_of_fac24 F) inj_cI2 cyc_I2 ha hcl hcl hn ⟨q, hq, hlt⟩)

end Minimality.TailR1Rows
