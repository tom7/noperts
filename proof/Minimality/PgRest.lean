module

public import Minimality.PgYu
public import Minimality.PgTie
public import Minimality.Lem256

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



open Minimality.Lem256 Minimality.PgYuP

namespace Minimality.PgRest

variable {x : Fin 7 → ℝ³}
/-! ## (1) `M.T < 0` -/

theorem R_signs (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t) :
    0 ≤ ⟪x 3 - x 2, x 0 - x 1⟫ ∧ ⟪x 3 - x 2, x 0 - x 1⟫ ≤ ⟪x 3 - x 2, x 6 - x 1⟫ ∧
      0 < ⟪x 3 - x 2, x 6 - x 1⟫ ∧ ⟪x 3 - x 2, x 2 - x 1⟫ ≤ 0 := by
  have hCR := h38_dom C.hF
  have hr := h38_hr C.hF
  have hq1 := C.hq1
  have hO : OB1 x := hCR.1
  have hp := p_pos F
  have hw := w_pos hCR
  have hwp := w_mul_p F
  rw [hq1] at hwp
  obtain ⟨-, -, -, hRH⟩ := Minimality.A33Rows.crown_pack hCR hr
  have hz6 := Minimality.A33Rows.z6_pos hCR hr
  obtain ⟨hmr, -⟩ := mirror_rows hCR hq1.le
  have hRP : x 3 - x 2 = Yf x 3 0 • ((x 0 - x 1) + omega3 x • (x 6 - x 1)) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hxY F 3, hq1]
    have : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
    rw [this]; module
  set a := ⟪x 3 - x 2, x 0 - x 1⟫ with ha
  set b := ⟪x 3 - x 2, x 2 - x 1⟫ with hb
  set c := ⟪x 3 - x 2, x 6 - x 1⟫ with hc
  have hc0 : 0 < c := by rw [hc, real_inner_comm]; exact hz6
  have hRH' : 0 ≤ a + omega3 x * b := by
    rw [inner_add_right, real_inner_smul_right] at hRH; exact hRH
  have hca : a ≤ c := by
    have e : c - a = ⟪x 3 - x 2, (x 6 - x 1) - (x 0 - x 1)⟫ := by rw [inner_sub_right]
    have e2 : ⟪x 3 - x 2, (x 6 - x 1) - (x 0 - x 1)⟫ =
        Yf x 3 0 * ⟪(x 0 - x 1) + omega3 x • (x 6 - x 1), (x 6 - x 1) - (x 0 - x 1)⟫ := by
      rw [hRP, real_inner_smul_left]
    have e3 : ⟪(x 0 - x 1) + omega3 x • (x 6 - x 1), (x 6 - x 1) - (x 0 - x 1)⟫ =
        ⟪(x 6 - x 1) - (x 0 - x 1), (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ := real_inner_comm _ _
    rw [vA] at e3
    have : 0 ≤ c - a := by
      rw [e, e2, e3]
      apply mul_nonneg hp.le
      linarith only [hmr]
    linarith
  have hb0 : b ≤ 0 := by
    have e : b = Yf x 3 0 * (⟪x 0 - x 1, x 2 - x 1⟫ + omega3 x * ⟪x 6 - x 1, x 2 - x 1⟫) := by
      rw [hb, hRP, real_inner_smul_left, inner_add_left, real_inner_smul_left]
    have c1 := hO.1
    have c2 := hO.2.2
    rw [real_inner_comm] at c2
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith only [mul_nonneg hw.le (neg_nonneg.2 c2), c1, hw, c2])
  have ha0 : 0 ≤ a := by linarith only [mul_nonneg hw.le (neg_nonneg.2 hb0), hRH', hw, hb0]
  exact ⟨ha0, hca, hc0, hb0⟩

theorem pg_coords (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t) :
    0 < Yf x 4 1 ∧ 0 < Yf x 5 1 ∧ 0 < Yf x 5 2 ∧
    0 < Yf x 5 1 * Yf x 4 2 - Yf x 5 2 * Yf x 4 1 ∧
    0 < Yf x 5 1 * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 5 0 + Yf x 5 2 - 1) := by
  have hCR := h38_dom C.hF
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have H : Minimality.T24.ResidueRows.Facts (Yf x) s t :=
    Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3
  obtain ⟨-, hb4, -⟩ := yf_pos' F 4 (by decide)
  obtain ⟨-, he, hf⟩ := yf_pos' F 5 (by decide)
  refine ⟨hb4, he, hf, ?_, ?_⟩
  · have ha1 := H.a1
    simp only [H.hY0, H.hY1] at ha1
    rw [show (![0, 0, 0] : Fin 3 → ℝ) - ![1, 0, 0] = ![-1, 0, 0] from by
      ext i; fin_cases i <;> norm_num] at ha1
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at ha1
    simp at ha1
    linarith
  · have hb5 := H.b5
    simp only [H.hY0, H.hY6] at hb5
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hb5
    simp at hb5
    nlinarith

theorem mR_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t) :
    0 < ⟪x 4 - x 0, x 3 - x 2⟫ := by
  obtain ⟨ha0, hca, hc0, hb0⟩ := R_signs F C
  obtain ⟨hb, he, hf, hK2, hK12⟩ := pg_coords F C
  have hNR : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := C.hNP
  have hM : x 4 - x 0 = (Yf x 4 0 - 1) • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, hxY F 4]; module
  have hN : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, hxY F 5]; module
  have cA := real_inner_comm (x 3 - x 2) (x 0 - x 1)
  have cB := real_inner_comm (x 3 - x 2) (x 2 - x 1)
  have cC := real_inner_comm (x 3 - x 2) (x 6 - x 1)
  rw [hN] at hNR
  rw [hM]
  simp only [inner_add_left, real_inner_smul_left] at hNR ⊢
  rw [cA, cB, cC] at hNR ⊢
  set α := ⟪x 3 - x 2, x 0 - x 1⟫
  set β := ⟪x 3 - x 2, x 2 - x 1⟫
  set γ := ⟪x 3 - x 2, x 6 - x 1⟫
  set a := Yf x 4 0; set b := Yf x 4 1; set c := Yf x 4 2
  set d := Yf x 5 0; set e := Yf x 5 1; set f := Yf x 5 2
  have key : e * ((a - 1) * α + b * β + c * γ) =
      (e * (a - 1) - b * (d - 1)) * α + (e * c - f * b) * γ := by
    linear_combination b * hNR
  have hK1 : 0 < (e * (a - 1) - b * (d - 1)) + (e * c - f * b) := by linarith only [hK12]
  have hpos : 0 < (e * (a - 1) - b * (d - 1)) * α + (e * c - f * b) * γ := by
    rcases le_total 0 (e * (a - 1) - b * (d - 1)) with h | h
    · linarith only [mul_nonneg h ha0, mul_pos (show 0 < e * c - f * b by nlinarith) hc0, hK2, h, ha0, hc0]
    · linarith only [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 hca), mul_pos hK1 hc0, h, hca, hK1, hc0]
  rw [← key] at hpos
  exact pos_of_mul_pos_right hpos he.le

theorem pgMT : PgYuP.PgMT := by
  intro x F s t C
  have hCR := h38_dom C.hF
  have hr := h38_hr C.hF
  have hw := w_pos hCR
  have hp := p_pos F
  have hq1 := C.hq1
  have hMR := mR_pos F C
  have hA := (Minimality.A11.crown_data_of_rgt1 hCR hr).2.2.2.1.2.2.1
  have hb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by simp [bE9, capView]
  rw [hb, ← sub_nonneg, ← inner_sub_left] at hA
  have hP' : ⟪x 4 - x 0, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ ≤ 0 := by
    have e : ⟪x 4 - x 0, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ =
        -⟪x 0 - x 4, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ := by
      rw [← inner_neg_left]; congr 1; abel
    rw [e]; linarith
  have hRP : x 3 - x 2 = Yf x 3 0 • ((x 0 - x 1) + omega3 x • (x 6 - x 1)) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hxY F 3, hq1]
    have hwp := w_mul_p F
    rw [hq1] at hwp
    have : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
    rw [this]; module
  have hP : 0 < ⟪x 4 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ := by
    rw [hRP, real_inner_smul_right] at hMR
    exact pos_of_mul_pos_right hMR hp.le
  have e : ⟪x 4 - x 0, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ -
      ⟪x 4 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ = omega3 x * ⟪x 4 - x 0, x 2 - x 6⟫ := by
    rw [← inner_sub_right, show (x 0 - x 1) + omega3 x • (x 2 - x 1) - ((x 0 - x 1) + omega3 x • (x 6 - x 1))
      = omega3 x • (x 2 - x 6) by module, real_inner_smul_right]
  by_contra hn; push Not at hn
  linarith only [mul_nonneg hw.le hn, hP', hP, e, hw, hn]

/-! ## (3) `y.u = 0 -> Orth235` -/

theorem li_MN (F : S0xFac 9 s0x_S24 x) : LinearIndependent ℝ ![x 4 - x 0, x 5 - x 0] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h2 := congrArg (fun v => ⟪F.N 2, v⟫) h
  have h4 := congrArg (fun v => ⟪F.N 4, v⟫) h
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at h2 h4
  rw [f5_n2 F] at h2
  rw [A38b.mN4 F] at h4
  have a2 := f4_n2 F
  have a4 := f5_n4 F
  have hs : s = 0 := by
    have : s * ⟪F.N 2, x 4 - x 0⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h a2.ne
  subst hs
  refine ⟨rfl, ?_⟩
  have : t * ⟪F.N 4, x 5 - x 0⟫ = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h a4.ne

theorem orth_of_yu0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t)
    (hyN : ⟪x 2 - x 5, x 5 - x 0⟫ = 0) (hyu : ⟪x 2 - x 5, x 3 - x 5⟫ = 0) : Orth235 x F := by
  have hCR := h38_dom C.hF
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hu : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    calc x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
      _ = _ := by rw [hx3]; module
  have hyM : ⟪x 2 - x 5, x 4 - x 0⟫ = 0 := by
    rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right, hyN] at hyu
    have : s * ⟪x 2 - x 5, x 4 - x 0⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hs.ne'
    · exact h
  have z34 : ⟪x 4 - x 0, F.N 3⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have z35 : ⟪x 5 - x 0, F.N 3⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  obtain ⟨κ, hκ⟩ := perp_line (x 4 - x 0) (x 5 - x 0) (F.N 3) (x 2 - x 5) (li_MN F) (N_ne_zero F 3)
    z34 z35 (by rw [real_inner_comm]; exact hyM) (by rw [real_inner_comm]; exact hyN)
  have hneg : ⟪F.N 3, x 2 - x 5⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have hn3 : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.2 (N_ne_zero F 3)
  rw [hκ, real_inner_smul_right] at hneg
  have hκ0 : κ < 0 := by
    by_contra hc; push Not at hc
    linarith only [mul_nonneg hc hn3.le, hneg, hc, hn3]
  have hQ : F.N 3 = (-κ)⁻¹ • (x 5 - x 2) := by
    have e : x 5 - x 2 = (-κ) • F.N 3 := by
      rw [show x 5 - x 2 = -(x 2 - x 5) by abel, hκ]; module
    rw [e, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  exact orth235_of_w F C.hF C.hO (inv_pos.2 (by linarith)) hQ

/-! ## (3) `PgOrth`, modulo the two sign contradictions of Astra 2c -/

/-- `y.N = 0`, `y.u < 0` is impossible (needs `T.N > 0` and rule 8 for all `h`). -/
def OrthNeg : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PgCtx x F s t →
  ⟪x 2 - x 5, x 5 - x 0⟫ = 0 → ⟪x 2 - x 5, x 3 - x 5⟫ < 0 → False

/-- `y.N = 0`, `y.u > 0` is impossible (the 2b starting argument with `B* = 0`). -/
def OrthPos : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PgCtx x F s t →
  ⟪x 2 - x 5, x 5 - x 0⟫ = 0 → 0 < ⟪x 2 - x 5, x 3 - x 5⟫ → False

theorem pgOrth_of (hn : OrthNeg) (hp : OrthPos) : A42ge.PgOrth := by
  intro x F s t C hyN
  rcases lt_trichotomy ⟪x 2 - x 5, x 3 - x 5⟫ (0 : ℝ) with h | h | h
  · exact (hn x F s t C hyN h).elim
  · exact orth_of_yu0 F C hyN h
  · exact (hp x F s t C hyN h).elim

/-! ## (2') Astra A45 sec. 2: `p = d` forces `T.u < 0` -/

set_option maxHeartbeats 1600000 in
theorem eq5_scalar (w p e f g i j k X Y H L K : ℝ) (hw : 0 < w) (hp : 1 ≤ p) (he : 0 < e) (he1 : e < 1)
    (hf : 0 < f) (hr : 1 < w * p) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hX : 0 < X) (hY : 0 < Y)
    (hgi : i ^ 2 < g * X) (m1 : w * (X + i) ≤ g + i) (m2 : g + j ≤ w * (Y + j))
    (hH : H = g - w * j) (hL : L = i + w * k) (hK : K = w * Y - j)
    (hHL : w * L ≤ H) (hK0 : 0 < K) (h3 : e * L = (p - 1) * H + f * K) :
    (1 - e) * (X + k) < (w * p - f) * (Y + k) := by
  have hKH : H ≤ K := by rw [hH, hK]; linarith
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hH0 : 0 ≤ H := le_trans (mul_nonneg hw.le hL0) hHL
  have hLpos : 0 < L := by
    have : 0 < e * L := by linarith only [h3, mul_nonneg (sub_nonneg.2 hp) hH0, mul_pos hf hK0]
    exact pos_of_mul_pos_right this he.le
  have hYk : 0 < Y + k := by linarith
  have hXk : 0 < X + k := by linarith
  have hm : w * (X - Y) ≤ (1 - w) * (i - j) := by linarith only [m1, m2]
  rcases le_or_gt 1 w with hw1 | hw1
  · -- w >= 1
    have hfe : f ≤ e := by
      have a1 : f * K ≤ e * L := by linarith only [h3, mul_nonneg (sub_nonneg.2 hp) hH0]
      have a2 : f * (w * L) ≤ f * K := mul_le_mul_of_nonneg_left (le_trans hHL hKH) hf.le
      have a3 : f * L ≤ f * (w * L) := by linarith only [mul_nonneg (mul_nonneg hf.le hL0) (sub_nonneg.2 hw1)]
      exact le_of_mul_le_mul_right (a3.trans (a2.trans a1)) hLpos
    have hrf : w * (1 - e) < w * p - f := by
      rcases hw1.lt_or_eq with h | h
      · linarith only [hfe, mul_nonneg hw.le (sub_nonneg.2 hp), mul_pos he (sub_pos.2 h)]
      · subst h; linarith only [hr, hfe]
    have hXY : X ≤ w * Y := by
      have b1 : j < w * Y := by rw [hK] at hK0; linarith
      have : w * (X - w * Y) ≤ 0 := by linarith only [hm, mul_nonneg (sub_nonneg.2 hw1) hi, mul_nonneg (sub_nonneg.2 hw1) (sub_nonneg.2 b1.le)]
      exact sub_nonpos.1 (nonpos_of_mul_nonpos_right this hw)
    have hXk' : X + k ≤ w * (Y + k) := by
      linarith only [hXY, mul_nonneg hk (sub_nonneg.2 hw1)]
    linarith only [mul_le_mul_of_nonneg_left hXk' (sub_nonneg.2 he1.le), mul_lt_mul_of_pos_right hrf hYk]
  · -- 0 < w < 1
    have hHpos : 0 < H := lt_of_lt_of_le (mul_pos hw hLpos) hHL
    have s1 : w * (e * L) = w * (p - 1) * H + w * f * K := by rw [h3]; ring
    have s2 : w * f * H ≤ w * f * K := mul_le_mul_of_nonneg_left hKH (mul_nonneg hw.le hf.le)
    have s3 : (1 - w + w * f) * H < w * (e * L) := by
      linarith only [s1, s2, mul_pos (sub_pos.2 hr) hHpos]
    have s4 : (1 - w + w * f) * (w * L) ≤ (1 - w + w * f) * H :=
      mul_le_mul_of_nonneg_left hHL (by have := mul_pos hw hf; linarith)
    have hlt : 1 - w + w * f < e := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_right hc (mul_nonneg hw.le hL0)
      linarith
    have hf1 : f < 1 := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_left hc hw.le
      linarith
    have h6 : (1 - w) * (1 - f) * H < w * (e - f) * L := by
      have := mul_nonneg hf.le (sub_nonneg.2 hHL)
      linarith
    have h5 : (i - j) * L ≤ H * (X + k) := by
      rcases le_or_gt i (w * X) with hc | hc
      · linarith only [mul_nonneg hj hL0, mul_nonneg (sub_nonneg.2 hc) hL0, mul_nonneg hX.le (sub_nonneg.2 hHL),
          mul_nonneg hH0 hk]
      · have hg' : 0 ≤ g - w * i := by
          rw [hH, hL] at hHL
          linarith only [hHL, mul_nonneg hw.le hj, mul_nonneg (mul_nonneg hw.le hw.le) hk]
        have idn : H * (X + k) - (i - j) * L = (g * X - i ^ 2) + k * (g - w * i) + j * (i - w * X) := by
          rw [hH, hL]; ring
        linarith only [idn, hgi, mul_nonneg hk hg', mul_nonneg hj (sub_nonneg.2 hc.le)]
    have c1 := mul_lt_mul_of_pos_right h6 hXk
    have c2 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (sub_nonneg.2 hw1.le) (sub_nonneg.2 hf1.le))
    have c3 := mul_le_mul_of_nonneg_left hm (mul_nonneg (sub_nonneg.2 hf1.le) hL0)
    have key : (w * L) * ((1 - f) * (X - Y)) < (w * L) * ((e - f) * (X + k)) := by linarith only [c1, c2, c3]
    have key2 := lt_of_mul_lt_mul_left key (mul_nonneg hw.le hL0)
    linarith only [key2, mul_lt_mul_of_pos_right hr hYk]

set_option maxHeartbeats 800000 in
theorem Tneg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t)
    (h5 : ⟪F.N 5, x 3 - x 5⟫ = 0) : ⟪x 2 - x 6, x 3 - x 5⟫ < 0 := by
  have hCR := h38_dom C.hF
  have hr := h38_hr C.hF
  have hq1 := C.hq1
  have hO : OB1 x := hCR.1
  have hp := p_pos F
  have hw := w_pos hCR
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht0 : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hwp := w_mul_p F
  rw [hq1] at hwp
  have hr2 : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
  obtain ⟨-, -, -, hRH⟩ := Minimality.A33Rows.crown_pack hCR hr
  have hz6 := Minimality.A33Rows.z6_pos hCR hr
  obtain ⟨hmr, -⟩ := mirror_rows hCR hq1.le
  have hRP : x 3 - x 2 = Yf x 3 0 • ((x 0 - x 1) + omega3 x • (x 6 - x 1)) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hxY F 3, hq1, hr2]; module
  -- Gram letters
  have eAA : ⟪x 0 - x 1, x 0 - x 1⟫ = gG x := rfl
  have eBB : ⟪x 2 - x 1, x 2 - x 1⟫ = gX x := rfl
  have eCC : ⟪x 6 - x 1, x 6 - x 1⟫ = gY x := rfl
  have eAB : ⟪x 0 - x 1, x 2 - x 1⟫ = -gI x := by simp [gI]
  have eAC : ⟪x 0 - x 1, x 6 - x 1⟫ = -gJ x := by simp [gJ]
  have eBC : ⟪x 2 - x 1, x 6 - x 1⟫ = -gK x := by simp [gK]
  have eBA : ⟪x 2 - x 1, x 0 - x 1⟫ = -gI x := by rw [real_inner_comm, eAB]
  have eCA : ⟪x 6 - x 1, x 0 - x 1⟫ = -gJ x := by rw [real_inner_comm, eAC]
  have eCB : ⟪x 6 - x 1, x 2 - x 1⟫ = -gK x := by rw [real_inner_comm, eBC]
  have hI := gI_nn hO
  have hJ := gJ_nn hO
  have hK := gK_nn hO
  have hX := gX_pos F
  have hY := gY_pos F
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hg : 0 < gG x := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have hgi := gI_sq_lt F hO
  have m1 : omega3 x * (gX x + gI x) ≤ gG x + gI x := by
    have hbox := C.hF.hD
    have g01 : Gm x 0 1 = -gI x := by simp only [gI, neg_neg]; rfl
    have g00 : Gm x 0 0 = gG x := rfl
    have g11 : Gm x 1 1 = gX x := rfl
    rw [g00, g01, g11] at hbox; linarith
  have m2 : gG x + gJ x ≤ omega3 x * (gY x + gJ x) := by
    have := hmr; rw [eAA, eAC, eCC] at this; linarith
  -- p = d
  have nA : ⟪F.N 5, x 0 - x 1⟫ = F.f 5 (x 0) := by
    rw [F.inner_sub, F.zero 5 1 (by decide)]; ring
  have nB : ⟪F.N 5, x 2 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 5 1 (by decide), F.zero 5 2 (by decide)]; ring
  have nC : ⟪F.N 5, x 6 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 5 1 (by decide), F.zero 5 6 (by decide)]; ring
  have hu : x 3 - x 5 = (Yf x 3 0 - Yf x 5 0) • (x 0 - x 1) + (Yf x 3 1 - Yf x 5 1) • (x 2 - x 1) +
      (Yf x 3 2 - Yf x 5 2) • (x 6 - x 1) := by
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, hxY F 3, hxY F 5]; module
  have cA : Yf x 3 0 - Yf x 5 0 = 0 := by
    rw [hu] at h5
    simp only [inner_add_right, real_inner_smul_right, nA, nB, nC] at h5
    have : (Yf x 3 0 - Yf x 5 0) * F.f 5 (x 0) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (F.neg 5 0 (by decide)).ne
  have hd1 : 1 ≤ Yf x 5 0 := by
    have h := C.hN5
    rw [A42ge.n5_N F] at h
    have hf5 := F.neg 5 0 (by decide)
    by_contra hc; push Not at hc
    linarith only [h, mul_pos (sub_pos.2 hc) (neg_pos.2 hf5)]
  have hu2 : x 3 - x 5 = (1 - Yf x 5 1) • (x 2 - x 1) + (omega3 x * Yf x 3 0 - Yf x 5 2) • (x 6 - x 1) := by
    rw [hu, cA, hq1, hr2]; module
  have hp1 : 1 ≤ Yf x 3 0 := by linarith
  obtain ⟨-, he, hf⟩ := yf_pos' F 5 (by decide)
  obtain ⟨-, hb4, -⟩ := yf_pos' F 4 (by decide)
  have he1 : Yf x 5 1 < 1 := by
    have e1 : t * Yf x 5 1 = Yf x 3 1 - s * Yf x 4 1 := (TailTauPos.frame_eqs F hs ht0 hx3).2.1
    rw [hq1] at e1
    linarith only [e1, mul_pos hs hb4, mul_le_mul_of_nonneg_right C.ht1 he.le]
  have hNN : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, hxY F 5]; module
  set w := omega3 x with hwdef
  set p := Yf x 3 0 with hpdef
  -- scalar facts
  have hNR := C.hNP
  rw [hRP, real_inner_smul_right, hNN] at hNR
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, eAA, eCC, eAC,
    eBC, eBA, eCA] at hNR
  have hNR' : Yf x 5 1 * (gI x + w * gK x) = (p - 1) * (gG x - w * gJ x) + Yf x 5 2 * (w * gY x - gJ x) := by
    have hd : Yf x 5 0 = p := by linarith
    rw [hd] at hNR
    have := (mul_eq_zero.1 hNR).resolve_left hp.ne'
    linarith
  have hRH' := hRH
  rw [hRP, real_inner_smul_left] at hRH'
  have e_ : (x 0 - x 1) + omega3 x • (x 2 - x 1) = (x 0 - x 1) + w • (x 2 - x 1) := rfl
  have hRH2 : 0 ≤ ⟪(x 0 - x 1) + w • (x 6 - x 1), (x 0 - x 1) + w • (x 2 - x 1)⟫ := by
    have := hRH
    rw [hRP, real_inner_smul_left] at this
    exact nonneg_of_mul_nonneg_right this hp
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, eAA, eAB,
    eCA, eCB] at hRH2
  have hz2 := hz6
  rw [hRP, real_inner_smul_right] at hz2
  have hz3 : 0 < ⟪x 6 - x 1, (x 0 - x 1) + w • (x 6 - x 1)⟫ := pos_of_mul_pos_right hz2 hp.le
  simp only [inner_add_right, real_inner_smul_right, eCA, eCC] at hz3
  have hsc := eq5_scalar w p (Yf x 5 1) (Yf x 5 2) (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x)
    (gG x - w * gJ x) (gI x + w * gK x) (w * gY x - gJ x) hw hp1 he he1 hf (by rw [← hr2]; exact hr) hI hJ hK hX hY hgi
    m1 m2 rfl rfl rfl (by linarith only [hRH2]) (by linarith only [hz3]) hNR'
  have hd : Yf x 5 0 = p := by linarith
  have hT : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  rw [hT, hu2]
  rw [inner_sub_left]
  simp only [inner_add_right, real_inner_smul_right, eBB, eCC, eBC, eCB]
  linarith only [hsc]

/-- (2) `PgEq5` (Astra A45 sec. 2): at `p = d` the supplied `T.u >= 0` is contradictory.  The hypotheses
`1 < t`, `0 < y.N`, `0 <= y.u`, `D.u >= 0` are not used. -/
theorem pgEq5 : PgYuP.PgEq5 := by
  intro x F s t C _ht _hB _hy h5 _hD hT
  exact absurd hT (not_le.2 (Tneg F C h5))

end Minimality.PgRest
