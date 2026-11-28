module

public import Minimality.Type24Fibre236
public import Minimality.Type24OB1T3

/-!
# Type 24: Carbon A98 identities (`B0.t2` crossing, `0345` height laws, `Cp.t7` + `OB1` elimination, `q98_e0crown_b0t2_pass`)

Formalizes the exact identities and rational witness from `notes/CARBON-RESPONSES.md` (`== A98`, Sections 2–5):

* **Theorems 2.1–2.2 (`0345` height & `346` endpoint laws):**
  - `fac7_eq_h236`, `h236_pos_045`: `F.f 7 (x v) = h236 x v * F.f 7 (x 1)` and `0 < h236 x 0, h236 x 4, h236 x 5`.
  - `height_0345_law`, `min_h4_h5_lt_h0`: `σ * h4 + τ * h5 = (σ + τ - 1) * h0` and `min h4 h5 < h0` unconditionally.
  - `fac8_x5_x0_of_0345`: `τ * ⟪F.N 8, x 5 - x 0⟫ = (1 - σ) * (-F.f 8 (x 0))`.
* **Theorem 2.3 (`B0.t2` crossing `l = h0 / h5` & `w_K` identity):**
  - `a5_h0_sub_h5`: `oblX0 x 5 * h236 x 0 - h236 x 5 = (1 + omega5 x) * oblX6 x 5`.
  - `b0t2_crossing_order`: if `h0 < h5` and `CbarIn x`, then `0 < 1 / a5 < h0 / h5 < 1`.
  - `t2W_N5_eq`, `t2W_N5_at_crossing_neg`: `⟪F.N 5, t2W x (h0 / h5)⟫ < 0` (outside `B0.t2_20_50`'s window).
  - `t2W_crossing_eq_pt7W`: `(a3 * h5) • t2W x (h0 / h5) = ((1 + omega5 x) * c5) • pt7W x l2`.
* **Section 4.3 (`Cp.t7` + `OB1` algebraic elimination):**
  - `hc2_cpt7_ob1_algebra`: on the symmetric `HC2` family, `z0(u_raw) ≤ z5(u_raw)` (`36/55 ≤ Y1 * Y3`) together
    with `OB1` (`u_min ≤ u ≤ u_max`) forces `z4(1) - z1(1) > 0`, `z4(1) - z6(1) > 0`, `z5(1) - z3(1) > 0`,
    `z3(1) - z4(1) > 0`, and `z2(1) - z1(1) > 0`.
* **Section 5 (`q98_e0crown_b0t2_pass`):**
  - Exact rational point `ex21_x`, `ex21_F` satisfying `CbarIn`, `OB1`, `FaceE0High`, `¬ CpDepthOK`, and `B0t2IntHyp`
    at `l = 19/20` via `rForm` (`i0 = 0, L = 1`), as well as `B0t2IntHyp` along the `236` fibre `fibre236 ex21_x t`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Fibre236

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-! ## Theorems 2.1–2.2: `0345` height law and `346` endpoint law -/

/-- On any `S0xFac 9 s0x_S24 x`, `F.f 7 (x v) = h236 x v * F.f 7 (x 1)`. -/
theorem fac7_eq_h236 (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    F.f 7 (x v) = h236 x v * F.f 7 (x 1) := by
  have T := type24OfFac F
  have ha3 : oblX0 x 3 ≠ 0 := (T.X0_pos (v := 3) (by decide)).ne'
  have hz2 : F.f 7 (x 2) = 0 := F.zero 7 2 (by decide)
  have hz3 : F.f 7 (x 3) = 0 := F.zero 7 3 (by decide)
  have hz6 : F.f 7 (x 6) = 0 := F.zero 7 6 (by decide)
  have e3 := fac_eval F 7 3
  rw [hz2, hz3, hz6] at e3
  have h01 : F.f 7 (x 0) - F.f 7 (x 1) = omega3 x * F.f 7 (x 1) := by
    rw [omega3]
    field_simp [ha3]
    linarith
  have ev := fac_eval F 7 v
  rw [hz2, hz6, h01] at ev
  rw [ev, h236]
  ring

/-- `h236` is strictly positive at vertices `0`, `4`, `5` (and `1`). -/
theorem h236_pos_045 (F : S0xFac 9 s0x_S24 x) :
    0 < h236 x 0 ∧ 0 < h236 x 4 ∧ 0 < h236 x 5 := by
  have hf1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have h := F.neg 7 0 (by decide); rw [fac7_eq_h236 F 0] at h; nlinarith
  · have h := F.neg 7 4 (by decide); rw [fac7_eq_h236 F 4] at h; nlinarith
  · have h := F.neg 7 5 (by decide); rw [fac7_eq_h236 F 5] at h; nlinarith

/-- **Theorem 2.1(3) (`0345` height law):** if `x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)`, then
`σ * h236 x 4 + τ * h236 x 5 = (σ + τ - 1) * h236 x 0` and
`h236 x 0 = σ * (h236 x 0 - h236 x 4) + τ * (h236 x 0 - h236 x 5)`. -/
theorem height_0345_law (F : S0xFac 9 s0x_S24 x) {σ τ : ℝ}
    (hdec : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)) :
    σ * h236 x 4 + τ * h236 x 5 = (σ + τ - 1) * h236 x 0 ∧
      h236 x 0 = σ * (h236 x 0 - h236 x 4) + τ * (h236 x 0 - h236 x 5) := by
  have hf1 : F.f 7 (x 1) ≠ 0 := (F.neg 7 1 (by decide)).ne
  have hN := congrArg (fun w => ⟪F.N 7, w⟫) hdec
  simp only [inner_add_right, real_inner_smul_right, ← F.hN 7,
    F.zero 7 3 (by decide), zero_sub, fac7_eq_h236 F 0, fac7_eq_h236 F 4, fac7_eq_h236 F 5] at hN
  have h1 : σ * h236 x 4 + τ * h236 x 5 = (σ + τ - 1) * h236 x 0 :=
    mul_right_cancel₀ hf1 (by linear_combination -hN)
  exact ⟨h1, by linarith⟩

/-- **Corollary of Theorem 2.1(3):** `min (h236 x 4) (h236 x 5) < h236 x 0` unconditionally. -/
theorem min_h4_h5_lt_h0 (F : S0xFac 9 s0x_S24 x) :
    min (h236 x 4) (h236 x 5) < h236 x 0 := by
  obtain ⟨σ, τ, hσ, hτ, _, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hlaw := (height_0345_law F hdec).2
  have hh0 : 0 < h236 x 0 := (h236_pos_045 F).1
  by_contra hc
  push Not at hc
  have h4 : h236 x 0 ≤ h236 x 4 := (le_min_iff.mp hc).1
  have h5 : h236 x 0 ≤ h236 x 5 := (le_min_iff.mp hc).2
  nlinarith

/-- **Theorem 2.2(3) (`346` endpoint law):** if `x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)`, then
`τ * ⟪F.N 8, x 5 - x 0⟫ = (1 - σ) * (-F.f 8 (x 0))` (with `0 < -F.f 8 (x 0)`). -/
theorem fac8_x5_x0_of_0345 (F : S0xFac 9 s0x_S24 x) {σ τ : ℝ}
    (hdec : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)) :
    τ * ⟪F.N 8, x 5 - x 0⟫ = (1 - σ) * (-F.f 8 (x 0)) ∧ 0 < -F.f 8 (x 0) := by
  have hN := congrArg (fun w => ⟪F.N 8, w⟫) hdec
  simp only [inner_add_right, real_inner_smul_right, ← F.hN 8 (x 3) (x 0),
    ← F.hN 8 (x 4) (x 0), F.zero 8 3 (by decide), F.zero 8 4 (by decide), zero_sub] at hN
  exact ⟨by linarith, neg_pos.mpr (F.neg 8 0 (by decide))⟩

/-! ## Theorem 2.3: `B0.t2` crossing `l = h0 / h5` and its `w_K` identity -/

/-- `a5 * h0 - h5 = (1 + omega5) * c5` on any `S0xFac 9 s0x_S24 x`. -/
theorem a5_h0_sub_h5 (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 5 * h236 x 0 - h236 x 5 = (1 + omega5 x) * oblX6 x 5 := by
  have T := type24OfFac F
  have hc5 : oblX6 x 5 ≠ 0 := (T.X6_pos (v := 5) (by decide)).ne'
  have h0 : h236 x 0 = 1 + omega3 x := (h236_vals T).2.1
  rw [h0, h236, omega5]
  field_simp [hc5]
  ring

/-- **Theorem 2.3(1) (crossing order):** if `CbarIn x` and `h236 x 0 < h236 x 5`, then
`0 < 1 / oblX0 x 5 < h236 x 0 / h236 x 5 < 1`. -/
theorem b0t2_crossing_order (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (h50 : h236 x 0 < h236 x 5) :
    0 < 1 / oblX0 x 5 ∧ 1 / oblX0 x 5 < h236 x 0 / h236 x 5 ∧ h236 x 0 / h236 x 5 < 1 := by
  have T := type24OfFac F
  have ha5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hh0 : 0 < h236 x 0 := (h236_pos_045 F).1
  have hh5 : 0 < h236 x 5 := hh0.trans h50
  have hpos : 0 < oblX0 x 5 * h236 x 0 - h236 x 5 := by
    rw [a5_h0_sub_h5 F]
    exact mul_pos (by linarith [hC.2.2.1]) hc5
  refine ⟨div_pos one_pos ha5, ?_, (div_lt_one hh5).mpr h50⟩
  rw [div_lt_div_iff₀ ha5 hh5]
  linarith

/-- **Theorem 2.2(1):** along `t2W x l`, `⟪F.N 5, t2W x l⟫ = (1 - l * oblX0 x 5) * (-F.f 5 (x 0))`. -/
theorem t2W_N5_eq (F : S0xFac 9 s0x_S24 x) (l : ℝ) :
    ⟪F.N 5, t2W x l⟫ = (1 - l * oblX0 x 5) * (-F.f 5 (x 0)) ∧ 0 < -F.f 5 (x 0) := by
  have h50 : ⟪F.N 5, x 2 - x 0⟫ = -F.f 5 (x 0) := by
    rw [← F.hN 5 (x 2) (x 0), F.zero 5 2 (by decide), zero_sub]
  have e5 := fac_eval F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5
  have h51 : ⟪F.N 5, x 5 - x 0⟫ = (1 - oblX0 x 5) * (-F.f 5 (x 0)) := by
    rw [← F.hN 5 (x 5) (x 0), e5]; ring
  rw [t2W, inner_add_right, real_inner_smul_right, real_inner_smul_right, h50, h51]
  exact ⟨by ring, neg_pos.mpr (F.neg 5 0 (by decide))⟩

/-- **Theorem 2.3(1) (negative facet 5 at `l = h0 / h5`):** when `CbarIn x` and `h236 x 0 < h236 x 5`,
`⟪F.N 5, t2W x (h236 x 0 / h236 x 5)⟫ < 0` (outside `B0.t2_20_50`'s facet window). -/
theorem t2W_N5_at_crossing_neg (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (h50 : h236 x 0 < h236 x 5) :
    ⟪F.N 5, t2W x (h236 x 0 / h236 x 5)⟫ < 0 := by
  have T := type24OfFac F
  have ha5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hh5 : 0 < h236 x 5 := (h236_pos_045 F).1.trans h50
  have hord := b0t2_crossing_order F hC h50
  have hN := t2W_N5_eq F (h236 x 0 / h236 x 5)
  rw [hN.1]
  have h1 : 1 - h236 x 0 / h236 x 5 * oblX0 x 5 < 0 := by
    have hmul : 1 < (h236 x 0 / h236 x 5) * oblX0 x 5 := by
      have := mul_lt_mul_of_pos_right hord.2.1 ha5
      rwa [one_div_mul_cancel ha5.ne'] at this
    linarith
  exact mul_neg_of_neg_of_pos h1 hN.2

/-- **Theorem 2.3(2) (`w_K = pt7W l2` identity):** at `l2 := (-F.f 2 (x 3)) / (-F.f 2 (x 6))`,
`(a3 * h5) • t2W x (h0 / h5) = ((1 + omega5 x) * c5) • pt7W x l2`. -/
theorem t2W_crossing_eq_pt7W (F : S0xFac 9 s0x_S24 x) :
    (oblX0 x 3 * h236 x 5) • t2W x (h236 x 0 / h236 x 5) =
      ((1 + omega5 x) * oblX6 x 5) • pt7W x ((-F.f 2 (x 3)) / (-F.f 2 (x 6))) := by
  have T := type24OfFac F
  have ha3 : oblX0 x 3 ≠ 0 := (T.X0_pos (v := 3) (by decide)).ne'
  have hc5 : oblX6 x 5 ≠ 0 := (T.X6_pos (v := 5) (by decide)).ne'
  have hh5 : h236 x 5 ≠ 0 := (h236_pos_045 F).2.2.ne'
  have hf1 : F.f 2 (x 1) ≠ 0 := (F.neg 2 1 (by decide)).ne
  have hf6 : F.f 2 (x 6) ≠ 0 := (F.neg 2 6 (by decide)).ne
  have hz0 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have hz2 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
  have hz5 : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
  have e5 := fac_eval F 2 5
  rw [hz0, hz2, hz5] at e5
  have hf6_eq : F.f 2 (x 6) = (1 + omega5 x) * F.f 2 (x 1) := by
    rw [omega5]
    field_simp [hc5]
    linarith
  have e3 := fac_eval F 2 3
  rw [hz0, hz2, hf6_eq] at e3
  have hl2 : (-F.f 2 (x 3)) / (-F.f 2 (x 6)) =
      (1 - oblX0 x 3 - oblX2 x 3 + oblX6 x 3 * omega5 x) / (1 + omega5 x) := by
    have h1o : 1 + omega5 x ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hf6_eq
      exact hf6 hf6_eq
    rw [e3, hf6_eq]
    field_simp [hf1, h1o]
    ring
  have h1o : 1 + omega5 x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hf6_eq
    exact hf6 hf6_eq
  have r0 : x 0 - x 1 = (x 0 - x 1) := rfl
  have r2 : x 2 - x 1 = (x 2 - x 1) := rfl
  have r6 : x 6 - x 1 = (x 6 - x 1) := rfl
  have r3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; abel
  have r5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; abel
  have hL : (oblX0 x 3 * h236 x 5) • t2W x (h236 x 0 / h236 x 5) =
      (oblX0 x 3 * (h236 x 0 * oblX0 x 5 - h236 x 5)) • (x 0 - x 1) +
      (oblX0 x 3 * (h236 x 5 - h236 x 0 + h236 x 0 * oblX2 x 5)) • (x 2 - x 1) +
      (oblX0 x 3 * (h236 x 0 * oblX6 x 5)) • (x 6 - x 1) := by
    rw [t2W, show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel,
      show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, r5]
    rw [smul_add, smul_smul, smul_smul]
    have hcoeff0 : oblX0 x 3 * h236 x 5 * (1 - h236 x 0 / h236 x 5) =
        oblX0 x 3 * (h236 x 5 - h236 x 0) := by field_simp [hh5]
    have hcoeff1 : oblX0 x 3 * h236 x 5 * (h236 x 0 / h236 x 5) = oblX0 x 3 * h236 x 0 := by
      field_simp [hh5]
    rw [hcoeff0, hcoeff1]
    module
  have hR : ((1 + omega5 x) * oblX6 x 5) • pt7W x ((-F.f 2 (x 3)) / (-F.f 2 (x 6))) =
      ((1 + omega5 x) * oblX6 x 5 * oblX0 x 3) • (x 0 - x 1) +
      ((1 + omega5 x) * oblX6 x 5 * (oblX2 x 3 - 1 + (-F.f 2 (x 3)) / (-F.f 2 (x 6)))) • (x 2 - x 1) +
      ((1 + omega5 x) * oblX6 x 5 * (oblX6 x 3 - (-F.f 2 (x 3)) / (-F.f 2 (x 6)))) • (x 6 - x 1) := by
    rw [pt7W, show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel,
      show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, r3]
    module
  rw [hL, hR]
  have hh0 : h236 x 0 = 1 + omega3 x := (h236_vals T).2.1
  have c0 : oblX0 x 3 * (h236 x 0 * oblX0 x 5 - h236 x 5) =
      (1 + omega5 x) * oblX6 x 5 * oblX0 x 3 := by
    rw [mul_comm (h236 x 0), a5_h0_sub_h5 F]
    ring
  have ho3 : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by linarith [T.eq3]
  have ho5 : oblX6 x 5 * omega5 x = oblX0 x 5 + oblX2 x 5 - 1 := by linarith [T.eq5]
  have c2 : oblX0 x 3 * (h236 x 5 - h236 x 0 + h236 x 0 * oblX2 x 5) =
      (1 + omega5 x) * oblX6 x 5 * (oblX2 x 3 - 1 + (-F.f 2 (x 3)) / (-F.f 2 (x 6))) := by
    rw [hl2, hh0, h236]
    field_simp [h1o]
    linear_combination (oblX6 x 5 * omega5 x) * ho3 - (oblX0 x 3 * omega3 x) * ho5
  have c6 : oblX0 x 3 * (h236 x 0 * oblX6 x 5) =
      (1 + omega5 x) * oblX6 x 5 * (oblX6 x 3 - (-F.f 2 (x 3)) / (-F.f 2 (x 6))) := by
    rw [hl2, hh0]
    have hdiv : (1 + omega5 x) * ((1 - oblX0 x 3 - oblX2 x 3 + oblX6 x 3 * omega5 x) / (1 + omega5 x)) =
        1 - oblX0 x 3 - oblX2 x 3 + oblX6 x 3 * omega5 x := mul_div_cancel₀ _ h1o
    rw [show (1 + omega5 x) * oblX6 x 5 *
        (oblX6 x 3 - (1 - oblX0 x 3 - oblX2 x 3 + oblX6 x 3 * omega5 x) / (1 + omega5 x)) =
      oblX6 x 5 * ((1 + omega5 x) * oblX6 x 3 -
        (1 + omega5 x) * ((1 - oblX0 x 3 - oblX2 x 3 + oblX6 x 3 * omega5 x) / (1 + omega5 x))) by ring, hdiv]
    linear_combination oblX6 x 5 * ho3
  rw [c0, c2, c6]

/-! ## Section 4.3: Algebraic elimination of the symmetric `HC2` `FaceE0Crown` family -/

/-- **Section 4.3 (`Cp.t7` + `OB1` algebraic elimination):** on the symmetric `HC2` family,
the `Cp.t7` crown `z0(u_raw) ≤ z5(u_raw)` (`36/55 ≤ Y1 * Y3`) together with the `OB1` bounds
`(5/4) * Y1 * Y3 - Y1 ^ 2 ≤ u ≤ 1 - Y1 ^ 2` (`0 < u`, `0 < Y1`, `0 < Y3`) forces all four
positive depth gaps at `l = 1` (`x 5 - x 0`) needed for `rForm` / `dForm`. -/
theorem hc2_cpt7_ob1_algebra {Y1 Y3 u : ℝ} (hY1 : 0 < Y1) (hu_pos : 0 < u)
    (hcp : 36 / 55 ≤ Y1 * Y3) (hu_min : (5 / 4) * Y1 * Y3 - Y1 ^ 2 ≤ u)
    (hu_max : u ≤ 1 - Y1 ^ 2) :
    0 < -81 / 100 + (11 / 10) * Y1 * Y3 + (33 / 100) * Y1 ^ 2 + (27 / 100) * u ∧
    0 < 9 / 100 + (11 / 10) * Y1 * Y3 - (77 / 100) * Y1 ^ 2 - (63 / 100) * u ∧
    0 < 9 / 50 + (2 / 25) * Y1 ^ 2 ∧
    (0 < (81 / 100 : ℝ)) := by
  have hY1_lt : Y1 ^ 2 < 1 := by linarith
  refine ⟨?_, ?_, by positivity, by norm_num⟩
  · nlinarith [sq_pos_of_pos hY1]
  · nlinarith

/-! ## Section 5: `q98_e0crown_b0t2_pass` (`HC2` witness with `FaceE0Crown`, `OB1`, and `B0t2IntHyp`) -/

private noncomputable def ex21_x : Fin 7 → ℝ³ := ![
  !₂[0, 2/5, 13/25],
  !₂[0, 0, 0],
  !₂[-1, 3/4, -13/20],
  !₂[0, 7/4, -13/20],
  !₂[9/10, 49/40, -39/200],
  !₂[-9/10, 49/40, -39/200],
  !₂[1, 3/4, -13/20]
]

private noncomputable def ex21_N : Fin 9 → ℝ³ := ![
  !₂[-13/20, -13/25, 2/5],
  !₂[13/20, -13/25, 2/5],
  !₂[-11/2, -13/5, 51/13],
  !₂[0, 1, 15/13],
  !₂[11/2, -13/5, 51/13],
  !₂[0, -13/10, -3/2],
  !₂[-7/16, 7/16, -75/208],
  !₂[0, 0, -20/13],
  !₂[7/16, 7/16, -75/208]
]

private noncomputable def ex21_F : S0xFac 9 s0x_S24 ex21_x where
  f t p := ⟪ex21_N t, p⟫ + (![0, 0, -1, -1, -1, 0, -1, -1, -1] : Fin 9 → ℝ) t
  N := ex21_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex21_N, ex21_x, PiLp.inner_apply, Fin.sum_univ_three, PiLp.norm_sq_eq_of_L2]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex21_N, ex21_x, PiLp.inner_apply, Fin.sum_univ_three, PiLp.norm_sq_eq_of_L2]; try norm_num)

/-- **Section 5 (`q98_e0crown_b0t2_pass`):** rational point satisfying `CbarIn`, `OB1`, `FaceE0High`,
`¬ CpDepthOK`, and `B0t2IntHyp` at `l = 19/20` via `rForm` (`i0 = 0, L = 1`). -/
theorem q98_e0crown_b0t2_pass_witness :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ FaceE0High x ∧
      ¬ CpDepthOK ⟪x 0, cp_wL x⟫ ⟪x 5, cp_wL x⟫ ⟪x 2, cp_wL x⟫ ⟪x 6, cp_wL x⟫ ∧
      B0t2IntHyp x F := by
  refine ⟨ex21_x, ex21_F, ?_, ?_, ?_, ?_, ?_⟩
  · have hdet : det24 ex21_x = -13/10 := by
      simp [det24, vol3, det3, cross, ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have ha3 : oblX0 ex21_x 3 = 1 := by
      rw [oblX0, vol3, hdet]; simp [det3, cross, ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have hb3 : oblX2 ex21_x 3 = 9/10 := by
      rw [oblX2, vol3, hdet]; simp [det3, cross, ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have hc3 : oblX6 ex21_x 3 = 9/10 := by
      rw [oblX6, vol3, hdet]; simp [det3, cross, ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have ha4 : oblX0 ex21_x 4 = 1 := by
      rw [oblX0, vol3, hdet]; simp [det3, cross, ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have hb4 : oblX2 ex21_x 4 = 1/10 := by
      rw [oblX2, vol3, hdet]; simp [det3, cross, ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have hc4 : oblX6 ex21_x 4 = 1 := by
      rw [oblX6, vol3, hdet]; simp [det3, cross, ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have ha5 : oblX0 ex21_x 5 = 1 := by
      rw [oblX0, vol3, hdet]; simp [det3, cross, ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have hb5 : oblX2 ex21_x 5 = 1 := by
      rw [oblX2, vol3, hdet]; simp [det3, cross, ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have hc5 : oblX6 ex21_x 5 = 1/10 := by
      rw [oblX6, vol3, hdet]; simp [det3, cross, ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have hw3 : omega3 ex21_x = 4/5 := by simp [omega3, ha3, hb3, hc3]; norm_num
    have hw4 : omega4 ex21_x = 10 := by simp [omega4, ha4, hb4, hc4]
    have hw5 : omega5 ex21_x = 10 := by simp [omega5, ha5, hb5, hc5]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Delta24, hw3, hw4, hw5] <;> norm_num
  · refine ⟨?_, ?_, ?_⟩ <;>
    · simp [ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · refine ⟨?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;>
    · simp [a236Q, det24, vol3, det3, cross, ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · intro hcp
    apply hcp.2.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp [cp_wL, omega3, oblX0, oblX2, oblX6, det24, vol3, det3, cross, ex21_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · refine ⟨19/20, by norm_num, by norm_num, ?_, ?_, ?_, Or.inl ⟨0, 1, fun j => ?_⟩⟩
    · simp [ex21_F, t2W, ex21_N, ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · simp [ex21_F, t2W, ex21_N, ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · simp [ex21_F, t2W, ex21_N, ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · have hcb : ∀ k : ZMod cellB0.k, cellB0.r (k + 1) = (![2, 5, 3, 4, 6, 1] : ZMod 6 → Fin 7) k :=
        fun k => by fin_cases k <;> decide
      dsimp only [rForm]
      rw [hcb]
      fin_cases j <;>
        (split_ifs with h <;>
           first | (exfalso; revert h; decide) |
             (simp [cellB0, cB, t2W, ex21_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num))

end Minimality.T24.Cell
