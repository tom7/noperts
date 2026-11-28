module

public import Minimality.Type24OffOB1B2C

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the `E26CondI` letters on `s = 1` / `TBs1` (job OSPEC31)

nopert229 notes/OPENSPECIAL-STRATEGY.md section 2s.  Oblique frame at `1`: `x v - x 0 = (a_v - 1) g0 + b_v g2 + c_v g6`
(`g_i = x i - x 1`), `e4 = x 4 - x 0`, `e5 = x 5 - x 0`, `d = x 6 - x 2`.  On the tie `TBs1` (`⟪x 2, e5⟫ = ⟪x 6, e5⟫`)
the five letters of `E26CondI` are two families of linear forms:

* along `e5` (`A`: `⟪x 1 - x 6, e5⟫ < 0`, `E`: `⟪e4, e5⟫ > 0`): any covector `w` with `⟪x 2, w⟫ = ⟪x 6, w⟫` obeys
  `dVU ⟪x 6 - x 1, w⟫ = a3 ⟪x 6 - x 4, w⟫ + a4 ⟪x 3 - x 6, w⟫` and
  `dVU ⟪e4, w⟫ = dVE ⟪x 6 - x 4, w⟫ + (a4 - 1 + b4 + c4) ⟪x 3 - x 6, w⟫` (`e26L_idA`, `e26L_idE`), where
  `dVU = a3 (1 - σ4) + a4 (σ3 - 1) > 0` is `x 4` strictly below the facet `236` (`e26L_dVU_pos`) and
  `dVE = a3 σ4 - (σ3 - 1)(a4 - 1)` (`σ_v = b_v + c_v`).  So with `h6hi` and the e26 side `⟪x 3 - x 6, e5⟫ > 0`,
  **`A` always holds** and `E` holds unless `dVE < 0`; on `s = 1`, `dVE = σ4 + a4 - 1 + t Z` with
  `Z = (a5 - 1) σ4 - σ5 (a4 - 1)` (`e26L_dVE_s1`), so `E` fails only where `t Z < 1 - a4 - σ4 < 0`.
* along `d` (`C`: `⟪x 6 - x 1, x 2 - x 6⟫ < 0`, `D`: `⟪x 2 - x 6, e4⟫ < 0`), with `τ = ⟪x 0 - x 1, x 2 - x 6⟫`,
  `X = ⟪x 1 - x 6, x 2 - x 6⟫`: `σ5 X = (a5 - 1) τ + b5 |d|²` and
  `σ5 ⟪x 6 - x 2, e4⟫ = τ Z + |d|² (b5 c4 - b4 c5)` (`e26L_idC`, `e26L_idD`).  So **`C` fails only where `τ < 0` and
  `a5 > 1`**, and **`D` fails only where `τ Z < 0`** (`b5 c4 > b4 c5` from the frame, `e26L_bc_pos`).

`e26L_letters`: on `s = 1`, `TBs1`, `h6hi`, the e26 side, off `E26CondI`, one of the three explicit failures holds.
Residue: `E26LRes` (both sides, the mirror through `pi24`), `Q45ResWR7 = Q45ResWR4 ∧ E26LRes`,
**`OpenSpecialR7`** (equivalent to `OpenSpecialR4`, `openSpecialR7_iff_R4`), chains `..._R7`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section E26L

/-- Inner products in the oblique frame at `1`. -/
theorem e26L_q (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (w : ℝ³) :
    ⟪x v, w⟫ = ⟪x 1, w⟫ + oblX0 x v * (⟪x 0, w⟫ - ⟪x 1, w⟫) + oblX2 x v * (⟪x 2, w⟫ - ⟪x 1, w⟫) +
      oblX6 x v * (⟪x 6, w⟫ - ⟪x 1, w⟫) := by
  have T := M4.type24OfFac F
  rw [T.rep v, inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, inner_sub_left, inner_sub_left, inner_sub_left]

/-- **`x 4` strictly below the facet `236`**: `dVU = a3 (1 - σ4) + a4 (σ3 - 1) > 0`. -/
theorem e26L_dVU_pos (F : S0xFac 9 s0x_S24 x) :
    0 < oblX0 x 3 * (1 - oblX2 x 4 - oblX6 x 4) + oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) := by
  have T := M4.type24OfFac F
  have e3 := M4.fac_eval F 7 3
  have e4 := M4.fac_eval F 7 4
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e4
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have f1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have key : oblX0 x 3 * F.f 7 (x 4) =
      F.f 7 (x 1) * (oblX0 x 3 * (1 - oblX2 x 4 - oblX6 x 4) + oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1)) := by
    linear_combination oblX0 x 3 * e4 - oblX0 x 4 * e3
  by_contra hc
  push Not at hc
  nlinarith [mul_neg_of_pos_of_neg ha3 f4, mul_nonneg_of_nonpos_of_nonpos f1.le hc]

/-- The frame bracket `b5 c4 - b4 c5 > 0` (from `b3`, `b4` of the open region). -/
theorem e26L_bc_pos (F : S0xFac 9 s0x_S24 x)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :
    0 < oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5 := by
  have T := M4.type24OfFac F
  have ha4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have ha5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have h : oblX0 x 4 * oblX0 x 5 * (oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5) =
      (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) * (oblX0 x 5 * oblX6 x 4) +
        (oblX0 x 5 * oblX2 x 4) * (oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) := by ring
  have hp : 0 < oblX0 x 4 * oblX0 x 5 * (oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5) := by
    rw [h]
    have hc4 : 0 < oblX0 x 5 * oblX6 x 4 := by nlinarith
    nlinarith [mul_pos b3 hc4, mul_pos (mul_pos ha5 hb4) b4]
  exact pos_of_mul_pos_right hp (mul_pos ha4 ha5).le

/-- **Identity `A`** (any `w` level on `x 2`, `x 6`): `dVU ⟪x 6 - x 1, w⟫ = a3 ⟪x 6 - x 4, w⟫ + a4 ⟪x 3 - x 6, w⟫`. -/
theorem e26L_idA (F : S0xFac 9 s0x_S24 x) (w : ℝ³) (hw : ⟪x 2, w⟫ = ⟪x 6, w⟫) :
    (oblX0 x 3 * (1 - oblX2 x 4 - oblX6 x 4) + oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1)) * ⟪x 6 - x 1, w⟫ =
      oblX0 x 3 * ⟪x 6 - x 4, w⟫ + oblX0 x 4 * ⟪x 3 - x 6, w⟫ := by
  rw [inner_sub_left, inner_sub_left, inner_sub_left, e26L_q F 3 w, e26L_q F 4 w, hw]
  ring

/-- **Identity `E`**: `dVU ⟪e4, w⟫ = dVE ⟪x 6 - x 4, w⟫ + (a4 - 1 + σ4) ⟪x 3 - x 6, w⟫`. -/
theorem e26L_idE (F : S0xFac 9 s0x_S24 x) (w : ℝ³) (hw : ⟪x 2, w⟫ = ⟪x 6, w⟫) :
    (oblX0 x 3 * (1 - oblX2 x 4 - oblX6 x 4) + oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1)) * ⟪x 4 - x 0, w⟫ =
      (oblX0 x 3 * (oblX2 x 4 + oblX6 x 4) - (oblX2 x 3 + oblX6 x 3 - 1) * (oblX0 x 4 - 1)) * ⟪x 6 - x 4, w⟫ +
        (oblX0 x 4 - 1 + oblX2 x 4 + oblX6 x 4) * ⟪x 3 - x 6, w⟫ := by
  rw [inner_sub_left, inner_sub_left, inner_sub_left, e26L_q F 3 w, e26L_q F 4 w, hw]
  ring

/-- **Identity `C`** on `TBs1`: `σ5 X = (a5 - 1) τ + b5 |d|²`. -/
theorem e26L_idC (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusBs1 x) :
    (oblX2 x 5 + oblX6 x 5) * ⟪x 1 - x 6, x 2 - x 6⟫ =
      (oblX0 x 5 - 1) * ⟪x 0 - x 1, x 2 - x 6⟫ + oblX2 x 5 * ⟪x 2 - x 6, x 2 - x 6⟫ := by
  have tie : ⟪x 5, x 2 - x 6⟫ = ⟪x 0, x 2 - x 6⟫ := by
    unfold Q45TieLocusBs1 at hT
    rw [inner_sub_right, inner_sub_right, real_inner_comm (x 5) (x 2), real_inner_comm (x 5) (x 6),
      real_inner_comm (x 0) (x 2), real_inner_comm (x 0) (x 6)] at hT
    rw [inner_sub_right, inner_sub_right]
    linarith
  have q5 := e26L_q F 5 (x 2 - x 6)
  simp only [inner_sub_left]
  linear_combination q5 - tie

/-- **Identity `D`** on `TBs1`: `σ5 ⟪x 6 - x 2, e4⟫ = τ Z + |d|² (b5 c4 - b4 c5)`, `Z = (a5 - 1) σ4 - σ5 (a4 - 1)`. -/
theorem e26L_idD (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusBs1 x) :
    (oblX2 x 5 + oblX6 x 5) * ⟪x 6 - x 2, x 4 - x 0⟫ =
      ⟪x 0 - x 1, x 2 - x 6⟫ * ((oblX0 x 5 - 1) * (oblX2 x 4 + oblX6 x 4) - (oblX2 x 5 + oblX6 x 5) * (oblX0 x 4 - 1)) +
        ⟪x 2 - x 6, x 2 - x 6⟫ * (oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5) := by
  have tie : ⟪x 5, x 2 - x 6⟫ = ⟪x 0, x 2 - x 6⟫ := by
    unfold Q45TieLocusBs1 at hT
    rw [inner_sub_right, inner_sub_right, real_inner_comm (x 5) (x 2), real_inner_comm (x 5) (x 6),
      real_inner_comm (x 0) (x 2), real_inner_comm (x 0) (x 6)] at hT
    rw [inner_sub_right, inner_sub_right]
    linarith
  have q4 := e26L_q F 4 (x 2 - x 6)
  have q5 := e26L_q F 5 (x 2 - x 6)
  have e : ⟪x 6 - x 2, x 4 - x 0⟫ = -⟪x 4 - x 0, x 2 - x 6⟫ := by
    rw [real_inner_comm, ← neg_sub (x 2) (x 6), inner_neg_right]
  rw [e]
  simp only [inner_sub_left]
  linear_combination (-(oblX2 x 5 + oblX6 x 5)) * q4 + (oblX2 x 4 + oblX6 x 4) * q5 -
    (oblX2 x 4 + oblX6 x 4) * tie

/-- **`s = 1` coordinates of `x 3`**: `a3 - 1 = s (a4 - 1) + t (a5 - 1)`, `b3 = s b4 + t b5`, `c3 = s c4 + t c5`
(read off the facets `126`, `016`, `012`). -/
theorem e26L_coords (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) ∧
      oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 ∧ oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
  have lin : ∀ k : Fin 9, F.f k (x 3) - F.f k (x 0) =
      s * (F.f k (x 4) - F.f k (x 0)) + t * (F.f k (x 5) - F.f k (x 0)) := by
    intro k
    have e := congrArg (fun w => ⟪F.N k, w⟫) hdec
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub k 3 0, F.inner_sub k 4 0, F.inner_sub k 5 0] at e
    exact e
  have ev : ∀ (k : Fin 9) (v : Fin 7), F.f k (x v) = F.f k (x 1) + oblX0 x v * (F.f k (x 0) - F.f k (x 1)) +
      oblX2 x v * (F.f k (x 2) - F.f k (x 1)) + oblX6 x v * (F.f k (x 6) - F.f k (x 1)) :=
    fun k v => M4.fac_eval F k v
  refine ⟨?_, ?_, ?_⟩
  · have l := lin 5
    have z1 := F.zero 5 1 (by decide); have z2 := F.zero 5 2 (by decide); have z6 := F.zero 5 6 (by decide)
    have f0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    rw [ev 5 3, ev 5 4, ev 5 5, z1, z2, z6] at l
    have : (oblX0 x 3 - 1 - (s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1))) * F.f 5 (x 0) = 0 := by
      linear_combination l
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · have l := lin 1
    have z1 := F.zero 1 1 (by decide); have z0 := F.zero 1 0 (by decide); have z6 := F.zero 1 6 (by decide)
    have f2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    rw [ev 1 3, ev 1 4, ev 1 5, z1, z0, z6] at l
    have : (oblX2 x 3 - (s * oblX2 x 4 + t * oblX2 x 5)) * F.f 1 (x 2) = 0 := by linear_combination l
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · have l := lin 0
    have z1 := F.zero 0 1 (by decide); have z0 := F.zero 0 0 (by decide); have z2 := F.zero 0 2 (by decide)
    have f6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    rw [ev 0 3, ev 0 4, ev 0 5, z1, z0, z2] at l
    have : (oblX6 x 3 - (s * oblX6 x 4 + t * oblX6 x 5)) * F.f 0 (x 6) = 0 := by linear_combination l
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith

/-- The quotient determinant `Z = (a5 - 1) σ4 - σ5 (a4 - 1)` (sign of `f_0345(x 6) - f_0345(x 2)`, section 2s). -/
noncomputable def e26LZ (x : Fin 7 → ℝ³) : ℝ :=
  (oblX0 x 5 - 1) * (oblX2 x 4 + oblX6 x 4) - (oblX2 x 5 + oblX6 x 5) * (oblX0 x 4 - 1)

/-- **On `s = 1`: `dVE = σ4 + a4 - 1 + t Z`.** -/
theorem e26L_dVE_s1 (F : S0xFac 9 s0x_S24 x) {t : ℝ}
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) :
    oblX0 x 3 * (oblX2 x 4 + oblX6 x 4) - (oblX2 x 3 + oblX6 x 3 - 1) * (oblX0 x 4 - 1) =
      oblX2 x 4 + oblX6 x 4 + oblX0 x 4 - 1 + t * e26LZ x := by
  obtain ⟨ha, hb, hc⟩ := e26L_coords F hdec
  have ha' : oblX0 x 3 = oblX0 x 4 + t * (oblX0 x 5 - 1) := by linarith
  rw [ha', hb, hc]; unfold e26LZ; ring

/-- **Letter `A` from `h6hi` on the e26 side** (`TBs1` only; no `s = 1`). -/
theorem e26L_A (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusBs1 x)
    (hhi : ⟪x 4, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫) (hB : 0 < ⟪x 3 - x 6, x 5 - x 0⟫) :
    ⟪x 1 - x 6, x 5 - x 0⟫ < 0 := by
  have T := M4.type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have ha4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hU := e26L_dVU_pos F
  have id := e26L_idA F (x 5 - x 0) hT
  have hhi' : 0 ≤ ⟪x 6 - x 4, x 5 - x 0⟫ := by rw [inner_sub_left]; linarith
  have h6 : 0 < ⟪x 6 - x 1, x 5 - x 0⟫ := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg ha3.le hhi', mul_pos ha4 hB, mul_nonpos_of_nonneg_of_nonpos hU.le hc]
  rw [← neg_sub (x 6) (x 1), inner_neg_left]; linarith

/-- **Letter `E` unless `dVE < 0`.** -/
theorem e26L_E (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (hT : Q45TieLocusBs1 x)
    (hhi : ⟪x 4, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫) (hB : 0 < ⟪x 3 - x 6, x 5 - x 0⟫)
    (hE : 0 ≤ oblX0 x 3 * (oblX2 x 4 + oblX6 x 4) - (oblX2 x 3 + oblX6 x 3 - 1) * (oblX0 x 4 - 1)) :
    0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
  have T := M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hU := e26L_dVU_pos F
  have id := e26L_idE F (x 5 - x 0) hT
  have hhi' : 0 ≤ ⟪x 6 - x 4, x 5 - x 0⟫ := by rw [inner_sub_left]; linarith
  have hk : 0 < oblX0 x 4 - 1 + oblX2 x 4 + oblX6 x 4 := by linarith
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hE hhi', mul_pos hk hB, mul_nonpos_of_nonneg_of_nonpos hU.le hc]

/-- **Letter `C` fails only where `τ < 0` and `a5 > 1`.** -/
theorem e26L_C (F : S0xFac 9 s0x_S24 x) (h5 : 1 ≤ oblX0 x 5) (hT : Q45TieLocusBs1 x)
    (hX : ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0) : ⟪x 0 - x 1, x 2 - x 6⟫ < 0 ∧ 1 < oblX0 x 5 := by
  have T := M4.type24OfFac F
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hd : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := by
    rw [← neg_sub (x 6) (x 2), inner_neg_neg]; exact real_inner_self_pos.2 (dw4_d_ne F)
  have id := e26L_idC F hT
  have hl : (oblX0 x 5 - 1) * ⟪x 0 - x 1, x 2 - x 6⟫ < 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (add_pos hb5 hc5).le hX, mul_pos hb5 hd]
  constructor
  · by_contra hc; push Not at hc
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ oblX0 x 5 - 1) hc]
  · by_contra hc; push Not at hc
    have : oblX0 x 5 = 1 := le_antisymm hc h5
    rw [this, sub_self, zero_mul] at hl; exact lt_irrefl _ hl

/-- **Letter `D` fails only where `τ Z < 0`.** -/
theorem e26L_D (F : S0xFac 9 s0x_S24 x) (hbc : 0 < oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5)
    (hT : Q45TieLocusBs1 x) (hD : 0 ≤ ⟪x 2 - x 6, x 4 - x 0⟫) : ⟪x 0 - x 1, x 2 - x 6⟫ * e26LZ x < 0 := by
  have T := M4.type24OfFac F
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hd : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := by
    rw [← neg_sub (x 6) (x 2), inner_neg_neg]; exact real_inner_self_pos.2 (dw4_d_ne F)
  have id := e26L_idD F hT
  have hD' : ⟪x 6 - x 2, x 4 - x 0⟫ ≤ 0 := by
    rw [← neg_sub (x 2) (x 6), inner_neg_left]; linarith
  unfold e26LZ
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (add_pos hb5 hc5).le hD', mul_pos hd hbc]

/-- The explicit failures on `s = 1`, `TBs1`, `h6hi`, the e26 side: `C` with `τ < 0 < a5 - 1`, `D` with `τ Z < 0`,
or `E` with `t Z < 1 - a4 - σ4`. -/
def E26LFail (x : Fin 7 → ℝ³) (t : ℝ) : Prop :=
  (⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0 ∧ ⟪x 0 - x 1, x 2 - x 6⟫ < 0 ∧ 1 < oblX0 x 5) ∨
    (0 ≤ ⟪x 2 - x 6, x 4 - x 0⟫ ∧ ⟪x 0 - x 1, x 2 - x 6⟫ * e26LZ x < 0 ∧
      (⟪x 2 - x 6, x 4 - x 0⟫ = 0 ∨ ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∨ (oblX0 x 5 = 1 ∧ 1 < oblX0 x 4))) ∨
    (⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∧ t * e26LZ x < 1 - oblX0 x 4 - oblX2 x 4 - oblX6 x 4)

/-- **Off `E26CondI` on `s = 1` / `TBs1` / `h6hi` / the e26 side, an explicit failure holds** (letter `A` never
fails, `e26L_A`; `B` is the side). -/
theorem e26L_letters (F : S0xFac 9 s0x_S24 x) {t : ℝ} (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hbc : 0 < oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hhi : ⟪x 4, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫) (hB : 0 < ⟪x 3 - x 6, x 5 - x 0⟫) (hn : ¬ E26CondI F)
    (hM : 0 < ⟪x 2 - x 6, x 4 - x 0⟫ → 0 < ⟪x 4 - x 0, x 5 - x 0⟫ →
      (1 < oblX0 x 5 ∨ (oblX0 x 5 = 1 ∧ oblX0 x 4 = 1)) → False) :
    E26LFail x t := by
  have hA := e26L_A F hT hhi hB
  by_cases hC : ⟪x 6 - x 1, x 2 - x 6⟫ < 0
  · by_cases hD : ⟪x 2 - x 6, x 4 - x 0⟫ < 0
    · by_cases hE : 0 < ⟪x 4 - x 0, x 5 - x 0⟫
      · exact absurd ⟨hA, hB, hC, hD, hE⟩ hn
      · push Not at hE
        refine Or.inr (Or.inr ⟨hE, ?_⟩)
        have hV := e26L_dVE_s1 F hdec
        by_contra hc; push Not at hc
        have := e26L_E F h4 hT hhi hB (by rw [hV]; linarith)
        linarith
    · push Not at hD
      refine Or.inr (Or.inl ⟨hD, e26L_D F hbc hT hD, ?_⟩)
      rcases hD.eq_or_lt with h0 | h0
      · exact Or.inl h0.symm
      by_cases hE : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0
      · exact Or.inr (Or.inl hE)
      push Not at hE
      rcases h5.lt_or_eq with h5' | h5'
      · exact (hM h0 hE (Or.inl h5')).elim
      by_cases h4' : oblX0 x 4 = 1
      · exact (hM h0 hE (Or.inr ⟨h5'.symm, h4'⟩)).elim
      exact Or.inr (Or.inr ⟨h5'.symm, lt_of_le_of_ne h4 (Ne.symm h4')⟩)
  · push Not at hC
    have hX : ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0 := by
      rw [← neg_sub (x 6) (x 1), inner_neg_left]; linarith
    exact Or.inl ⟨hX, e26L_C F h5 hT hX⟩

/-! ### The `D` failure on the e26 side: the mirror Bs view with the rim decided at level 2 -/

open Minimality.LexCell in

/-- Two lex triples with different third entries are comparable. -/
theorem e26L_lex_total {p q : ℝ × ℝ × ℝ} (h : p.2.2 ≠ q.2.2) : LexLt3 p q ∨ LexLt3 q p := by
  unfold LexLt3 LexPos3
  rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
  · left; left; linarith
  · rcases lt_trichotomy p.2.1 q.2.1 with h2 | h2 | h2
    · left; right; exact ⟨by linarith, Or.inl (by linarith)⟩
    · rcases lt_or_gt_of_ne h with h3 | h3
      · left; right; exact ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
      · right; right; exact ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
    · right; right; exact ⟨by linarith, Or.inl (by linarith)⟩
  · right; left; linarith

open Minimality.LexCell in
/-- **The mirror Bs view on the `D` failure** (OSPEC31, named lemma "BsMirD"): on `s = 1`, `TBs1`, the e26 side
`⟪x 3 - x 6, e5⟫ > 0`, `2` strictly above `6` along `e4` (letter `D` failing strictly) and the acute face angle
at `0`, the rim `0 4 3 6 2` of the mirror Bs view `(x 0 - x 5, x 4 - x 0, -N3)` is `RobUniLex`: along `-e5` the
depths fall `0 > 4 > 3` and rise `3 < 6`, `6 = 2` tie at level 1 and `6 < 2` at level 2 (`e4`); `0` vs `2` is
decided by level 3 at the latest (`f3(x 2) < 0`). -/
theorem bsCondSym_of_s1D (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : s = 1) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hB : 0 < ⟪x 3 - x 6, x 5 - x 0⟫) (hD : 0 < ⟪x 2 - x 6, x 4 - x 0⟫) (hE : 0 < ⟪x 4 - x 0, x 5 - x 0⟫)
    (ha : 1 < oblX0 x 5 ∨ (oblX0 x 5 = 1 ∧ oblX0 x 4 = 1)) : BsCondSym F s := by
  refine ⟨ha, Or.inl hs.le, fun h => absurd h (by rw [hs]; exact lt_irrefl 1), fun _ => ?_⟩
  have h34 : x 3 - x 4 = t • (x 5 - x 0) := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec, hs, one_smul]; abel
  have hE5 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 (bs1_e5_ne F)
  have zv : ∀ i : ZMod 5, bsZ (Sym.sym24 F) rimBB i =
      (⟪x (Sym.pi24 (rimBB i)), x (Sym.pi24 0) - x (Sym.pi24 4)⟫,
        ⟪x (Sym.pi24 (rimBB i)), x (Sym.pi24 5) - x (Sym.pi24 0)⟫, ⟪x (Sym.pi24 (rimBB i)), -F.N (Sym.sig24 3)⟫) :=
    fun i => rfl
  have r0 : rimBB 0 = 0 := rfl
  have r1 : rimBB 1 = 5 := rfl
  have r2 : rimBB 2 = 3 := rfl
  have r3 : rimBB 3 = 2 := rfl
  have r4 : rimBB 4 = 6 := rfl
  -- level-1 facts along `x 0 - x 5`
  have L10 : ⟪x 4, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ := by
    have := bs1_isub (x 0) (x 4) (x 0) (x 5)
    linarith
  have L21 : ⟪x 3, x 0 - x 5⟫ < ⟪x 4, x 0 - x 5⟫ := by
    have := bs1_isub (x 4) (x 3) (x 0) (x 5)
    rw [show x 3 - x 4 = t • (x 5 - x 0) from h34, real_inner_smul_left] at this
    nlinarith [mul_pos ht0 hE5]
  have L23 : ⟪x 3, x 0 - x 5⟫ < ⟪x 6, x 0 - x 5⟫ := by
    have := bs1_isub (x 3) (x 6) (x 0) (x 5)
    rw [← neg_sub (x 3) (x 6), inner_neg_left] at this
    linarith
  have T34 : ⟪x 6, x 0 - x 5⟫ = ⟪x 2, x 0 - x 5⟫ := by
    unfold Q45TieLocusBs1 at hT
    rw [inner_sub_right, inner_sub_right] at hT ⊢
    linarith
  have M34 : ⟪x 6, x 4 - x 0⟫ < ⟪x 2, x 4 - x 0⟫ := by
    rw [inner_sub_left] at hD; linarith
  have N02 : ⟪x 0, -F.N 3⟫ ≠ ⟪x 2, -F.N 3⟫ := by
    have e := F.inner_sub 3 2 0
    rw [F.zero 3 0 (by decide)] at e
    have f2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
    rw [inner_neg_right, inner_neg_right, real_inner_comm, real_inner_comm (F.N 3)]
    rw [inner_sub_right] at e
    intro h; linarith
  have h10 : LexLt3 (bsZ (Sym.sym24 F) rimBB 1) (bsZ (Sym.sym24 F) rimBB 0) := by
    rw [zv, zv, r0, r1]; simp only [Sym.pi24_0, Sym.pi24_4, Sym.pi24_5]
    exact Or.inl (by linarith)
  have h21 : LexLt3 (bsZ (Sym.sym24 F) rimBB 2) (bsZ (Sym.sym24 F) rimBB 1) := by
    rw [zv, zv, r1, r2]; simp only [Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    exact Or.inl (by linarith)
  have h23 : LexLt3 (bsZ (Sym.sym24 F) rimBB 2) (bsZ (Sym.sym24 F) rimBB 3) := by
    rw [zv, zv, r2, r3]; simp only [Sym.pi24_0, Sym.pi24_2, Sym.pi24_3, Sym.pi24_4]
    exact Or.inl (by linarith)
  have h34' : LexLt3 (bsZ (Sym.sym24 F) rimBB 3) (bsZ (Sym.sym24 F) rimBB 4) := by
    rw [zv, zv, r3, r4]; simp only [Sym.pi24_0, Sym.pi24_2, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6]
    exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
  have h04 : LexLt3 (bsZ (Sym.sym24 F) rimBB 0) (bsZ (Sym.sym24 F) rimBB 4) ∨
      LexLt3 (bsZ (Sym.sym24 F) rimBB 4) (bsZ (Sym.sym24 F) rimBB 0) := by
    refine e26L_lex_total (p := bsZ (Sym.sym24 F) rimBB 0) (q := bsZ (Sym.sym24 F) rimBB 4) ?_
    rw [zv, zv, r0, r4]; simp only [Sym.pi24_0, Sym.pi24_6, Sym.sig24_3]
    exact N02
  have h20 := lexLt3_trans' h21 h10
  refine robUniLex_five_dw4 _ h10 h21 h20 h34' ?_
  rcases h04 with h | h
  · exact Or.inl ⟨h, lexLt3_trans' h10 h, lexLt3_trans' h20 h⟩
  · exact Or.inr ⟨h, lexLt3_trans' h34' h⟩

open Minimality.LexCell in
/-- **Mirror of `bsCondSym_of_s1D`** on `t = 1`, `TCt1`: the main Bs view `(x 0 - x 4, x 5 - x 0, -N3)`, rim
`0 5 3 2 6`, when `⟪x 3 - x 2, e4⟫ > 0`, `6` strictly above `2` along `e5` and the face angle at `0` is acute. -/
theorem bsCond_of_t1D (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs0 : 0 < s) (ht : t = 1)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusCt1 x)
    (hB : 0 < ⟪x 3 - x 2, x 4 - x 0⟫) (hD : 0 < ⟪x 6 - x 2, x 5 - x 0⟫) (hE : 0 < ⟪x 4 - x 0, x 5 - x 0⟫)
    (ha : 1 < oblX0 x 4 ∨ (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1)) : BsCond F t := by
  refine ⟨ha, Or.inl ht.le, fun h => absurd h (by rw [ht]; exact lt_irrefl 1), fun _ => ?_⟩
  have h35 : x 3 - x 5 = s • (x 4 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hdec, ht, one_smul]; abel
  have hE4 : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 (bs1_e4_ne F)
  have zv : ∀ i : ZMod 5, bsZ F rimBB i =
      (⟪x (rimBB i), x 0 - x 4⟫, ⟪x (rimBB i), x 5 - x 0⟫, ⟪x (rimBB i), -F.N 3⟫) := fun i => rfl
  have r0 : rimBB 0 = 0 := rfl
  have r1 : rimBB 1 = 5 := rfl
  have r2 : rimBB 2 = 3 := rfl
  have r3 : rimBB 3 = 2 := rfl
  have r4 : rimBB 4 = 6 := rfl
  have L10 : ⟪x 5, x 0 - x 4⟫ < ⟪x 0, x 0 - x 4⟫ := by
    have := bs1_isub (x 0) (x 5) (x 0) (x 4)
    have c := real_inner_comm (x 4 - x 0) (x 5 - x 0)
    linarith
  have L21 : ⟪x 3, x 0 - x 4⟫ < ⟪x 5, x 0 - x 4⟫ := by
    have := bs1_isub (x 5) (x 3) (x 0) (x 4)
    rw [h35, real_inner_smul_left] at this
    nlinarith [mul_pos hs0 hE4]
  have L23 : ⟪x 3, x 0 - x 4⟫ < ⟪x 2, x 0 - x 4⟫ := by
    have := bs1_isub (x 3) (x 2) (x 0) (x 4)
    rw [← neg_sub (x 3) (x 2), inner_neg_left] at this
    linarith
  have T34 : ⟪x 2, x 0 - x 4⟫ = ⟪x 6, x 0 - x 4⟫ := by
    unfold Q45TieLocusCt1 at hT
    rw [inner_sub_right, inner_sub_right] at hT ⊢
    linarith
  have M34 : ⟪x 2, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫ := by
    rw [inner_sub_left] at hD; linarith
  have N06 : ⟪x 0, -F.N 3⟫ ≠ ⟪x 6, -F.N 3⟫ := by
    have e := F.inner_sub 3 6 0
    rw [F.zero 3 0 (by decide)] at e
    have f6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
    rw [inner_neg_right, inner_neg_right, real_inner_comm, real_inner_comm (F.N 3)]
    rw [inner_sub_right] at e
    intro h; linarith
  have h10 : LexLt3 (bsZ F rimBB 1) (bsZ F rimBB 0) := by
    rw [zv, zv, r0, r1]; exact Or.inl (by linarith)
  have h21 : LexLt3 (bsZ F rimBB 2) (bsZ F rimBB 1) := by
    rw [zv, zv, r1, r2]; exact Or.inl (by linarith)
  have h34' : LexLt3 (bsZ F rimBB 3) (bsZ F rimBB 4) := by
    rw [zv, zv, r3, r4]; exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
  have h04 : LexLt3 (bsZ F rimBB 0) (bsZ F rimBB 4) ∨ LexLt3 (bsZ F rimBB 4) (bsZ F rimBB 0) := by
    refine e26L_lex_total (p := bsZ F rimBB 0) (q := bsZ F rimBB 4) ?_
    rw [zv, zv, r0, r4]; exact N06
  have h20 := lexLt3_trans' h21 h10
  refine robUniLex_five_dw4 _ h10 h21 h20 h34' ?_
  rcases h04 with h | h
  · exact Or.inl ⟨h, lexLt3_trans' h10 h, lexLt3_trans' h20 h⟩
  · exact Or.inr ⟨h, lexLt3_trans' h34' h⟩

/-! ### The residue -/

/-- The `s = 1` side of the residue letters: on `TBs1`, `h6hi` and the e26 side, an explicit failure. -/
def E26LRes1 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  s = 1 → Q45TieLocusBs1 x → ⟪x 4, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫ → 0 < ⟪x 3 - x 6, x 5 - x 0⟫ → E26LFail x t

/-- Both sides: `s = 1` and its mirror `t = 1` (the same letters of `x ∘ pi24` with `s, t` swapped). -/
def E26LRes (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  E26LRes1 x s t ∧ E26LRes1 (x ∘ Sym.pi24) t s

/-- **Off both e26 views the letters fail explicitly** (`not_e26CondI_of_resS`, `e26L_letters` for `F` and
`Sym.sym24 F`). -/
theorem e26LRes_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : Q45ResSTS F s t) : E26LRes x s t := by
  have hbc := e26L_bc_pos F b3 b4
  constructor
  · intro hs hT hhi hB
    subst hs
    exact e26L_letters F h4 h5 hbc hdec hT hhi hB (not_e26CondI_of_resS F ht0 hdec h rfl hT)
      (fun hD hE ha => h.1.1.2.2.1 (bsCondSym_of_s1D F rfl ht0 hdec hT hB hD hE ha))
  · intro ht hT hhi hB
    subst ht
    have hdec' : (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 0 =
        (1 : ℝ) • ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0) + s • ((x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0) := by
      simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
      rw [hdec]; abel
    have hn : ¬ E26CondI (Sym.sym24 F) := fun hC => h.2.2 (e26ViewOK_of_I (Sym.sym24 F) rfl hs0 hdec' hT hC)
    have h4' : 1 ≤ oblX0 (x ∘ Sym.pi24) 4 := by rw [Sym.oblX0_comp_pi24, Sym.pi24_4]; exact h5
    have h5' : 1 ≤ oblX0 (x ∘ Sym.pi24) 5 := by rw [Sym.oblX0_comp_pi24, Sym.pi24_5]; exact h4
    have hbc' : 0 < oblX2 (x ∘ Sym.pi24) 5 * oblX6 (x ∘ Sym.pi24) 4 -
        oblX2 (x ∘ Sym.pi24) 4 * oblX6 (x ∘ Sym.pi24) 5 := by
      rw [Sym.oblX2_comp_pi24, Sym.oblX2_comp_pi24, Sym.oblX6_comp_pi24, Sym.oblX6_comp_pi24, Sym.pi24_4, Sym.pi24_5]
      linarith
    refine e26L_letters (Sym.sym24 F) h4' h5' hbc' hdec' hT hhi hB hn (fun hD hE ha => h.1.1.2.1 ?_)
    unfold Q45TieLocusBs1 at hT
    simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_2, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6]
      at hT hB hD hE
    rw [Sym.oblX0_comp_pi24, Sym.oblX0_comp_pi24, Sym.pi24_4, Sym.pi24_5] at ha
    have hT' : Q45TieLocusCt1 x := hT.symm
    have hE' : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by rw [real_inner_comm]; exact hE
    exact bsCond_of_t1D F hs0 rfl hdec hT' hB hD hE' ha

/-- `Q45ResWR4` with the explicit `E26CondI` failures `E26LRes` at its decomposition. -/
def Q45ResWR7 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR4 F ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
    E26LRes x s t

/-- **`Q45ResWR4 ⊆ Q45ResWR7`** under the frame signs. -/
theorem q45ResWR7_of_R4 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) (h : Q45ResWR4 F) : Q45ResWR7 F := by
  refine ⟨h, ?_⟩
  obtain ⟨s, t, hs, ht, hst, hd, hP⟩ := h.1.1.1.1.1.1
  exact ⟨s, t, hs, ht, hst, hd, e26LRes_of F hs ht h4 h5 b3 b4 hd hP.1.1.1.1⟩

/-- [OPEN] **The special piece with the `E26CondI` failures on `s = 1` / `t = 1` explicit (OSPEC31), Rupert form**:
`OpenSpecialR4` with `Q45ResWR7` in place of `Q45ResWR4` (equivalent: `openSpecialR7_iff_R4`). -/
def OpenSpecialR7 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR7 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR7 ↔ OpenSpecialR4`. -/
theorem openSpecialR7_iff_R4 : OpenSpecialR7 ↔ OpenSpecialR4 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR7_of_R4 h4 h5 b3 b4 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] Generic + special (OSPEC31 letters explicit) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R7 (h1 : OpenOB1) (h2 : OpenSpecialR7) : Open24Rupert :=
  open24Rupert_of_split_R4 h1 (openSpecialR7_iff_R4.1 h2)

end E26L

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR7` (OSPEC31). -/
theorem open24Rupert_of_cellCoverEmpty28_R7 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR7) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R4 hN (OSpec.openSpecialR7_iff_R4.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR7`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R7 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR7) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R4 hN (OSpec.openSpecialR7_iff_R4.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR7`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R7 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR7) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R4 hN (OSpec.openSpecialR7_iff_R4.1 hS)

end Minimality.T24.Cell
