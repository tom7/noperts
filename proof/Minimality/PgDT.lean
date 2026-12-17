module

public import Minimality.PgYu

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.O38SubC
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.A41f Minimality.A41f2
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b Minimality.A41j
open Minimality.A42ge

namespace Minimality.PgDT

variable {x : Fin 7 → ℝ³}

/-- `B.R <= 0` where `B = x2 - x1`, `R = x3 - x2` (from OB1 and `R = pA + rC`). -/
theorem BR_nonpos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A42ge.PgCtx x F s t) :
    ⟪x 3 - x 2, x 2 - x 1⟫ ≤ 0 := by
  have hCR := h38_dom C.hF
  have hq1 := C.hq1
  have hO : OB1 x := hCR.1
  have hp := p_pos F
  have hw := w_pos hCR
  have hwp := w_mul_p F
  rw [hq1] at hwp
  have hRP : x 3 - x 2 = Yf x 3 0 • ((x 0 - x 1) + omega3 x • (x 6 - x 1)) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hxY F 3, hq1]
    have : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
    rw [this]; module
  have c1 := hO.1
  have c2 := hO.2.2
  rw [real_inner_comm] at c2
  have e : ⟪x 3 - x 2, x 2 - x 1⟫ = Yf x 3 0 * (⟪x 0 - x 1, x 2 - x 1⟫ + omega3 x * ⟪x 6 - x 1, x 2 - x 1⟫) := by
    rw [hRP, real_inner_smul_left, inner_add_left, real_inner_smul_left]
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos hp.le (by nlinarith [mul_nonneg hw.le (neg_nonneg.2 c2)])

/-- `T.(x2 - x3) > 0`, `T = x2 - x6`. -/
theorem Tv_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A42ge.PgCtx x F s t) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  have hCR := h38_dom C.hF
  have hr := h38_hr C.hF
  have hz6 := Minimality.A33Rows.z6_pos hCR hr
  have hB := BR_nonpos F C
  have e : ⟪x 2 - x 6, x 2 - x 3⟫ = ⟪x 3 - x 2, x 6 - x 1⟫ - ⟪x 3 - x 2, x 2 - x 1⟫ := by
    rw [← inner_sub_right, real_inner_comm]
    have : (x 6 - x 1) - (x 2 - x 1) = x 6 - x 2 := by abel
    rw [this]
    rw [← inner_neg_neg]; congr 1 <;> abel
  rw [e]
  have hz : 0 < ⟪x 3 - x 2, x 6 - x 1⟫ := by rw [real_inner_comm]; exact hz6
  linarith

/-- general form: `T.u >= 0` and `n5(u) < 0` suffice (no `D.u`, `y.u`, `B*` hypotheses). -/
theorem pgDT_gen (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A42ge.PgCtx x F s t) (ht : 1 < t)
    (h5 : ⟪F.N 5, x 3 - x 5⟫ < 0) (hT : 0 ≤ ⟪x 2 - x 6, x 3 - x 5⟫) : Gen.LexAny F := by
  obtain ⟨s0, s1, s2, s4, s3, s6, s7, s8⟩ := PgYuP.signs_u F C ht
  have hR := PgYuP.r2_pos F C
  have n3v : ⟪F.N 3, x 2 - x 3⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have n6v : ⟪F.N 6, x 2 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 2 (by decide), F.zero 6 3 (by decide)]; ring
  have n6z : ⟪F.N 6, x 0 - x 5⟫ < 0 := by
    rw [F.inner_sub, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have n3u : ⟪F.N 3, x 3 - x 5⟫ = 0 := s3
  have h23 : LL x (x 3 - x 5) (x 2 - x 3) (x 0 - x 5) 2 3 := by
    apply ll_of_lt; rw [← sub_pos, ← inner_sub_left]; exact hR
  have h62 : LL x (x 3 - x 5) (x 2 - x 3) (x 0 - x 5) 6 2 := by
    apply ll_of_le_tie
    · rw [← sub_nonneg, ← inner_sub_left]; exact hT
    · rw [← sub_pos, ← inner_sub_left]; exact Tv_pos F C
  refine PgYuP.close2643 F (x 3 - x 5) (x 2 - x 3) (x 0 - x 5) (lp_neg s0) (lp_neg s1) (lp_neg s2)
    (lp_tie (by rw [n3u]; ring) (by linarith)) (lp_neg s4) (lp_neg h5)
    (lp_tie2 (by rw [s6]; ring) (by rw [n6v]; ring) (by linarith)) (lp_pos s7) (lp_pos s8) h23 (Or.inr h62)

theorem pgDTTie : PgYuP.PgDTTie := by
  intro x F s t C ht _ _ h5 _ hT
  exact pgDT_gen F C ht h5 (by rw [hT])

end Minimality.PgDT
