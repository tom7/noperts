module

public import Minimality.TriView246
public import Minimality.ResidueRShape
public import Minimality.TailTauPos
public import Minimality.TailFacetTieRes

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.TailFacetTieN17

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.A10
  Minimality.T24.A8 Minimality.T24.Q24 Minimality.T24 Minimality.T24.A15 Minimality.T24.A20
  Minimality.TailFacetTieWeak Minimality.TailFacetTieZ Minimality.TailFacetTieRes Minimality.Frame
  Minimality.ResidueRWindow Minimality.TailK2Close

variable {x : Fin 7 → ℝ³} {s t o3 o4 o5 : ℝ}

/-- the level-0 view `w = (x0 - x1) + ω3 (x6 - x1)` -/
noncomputable def wN (x : Fin 7 → ℝ³) (o3 : ℝ) : ℝ³ := (x 0 - x 1) + o3 • (x 6 - x 1)

theorem fw (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, wN x o3⟫ = (F.f k (x 0) - F.f k (x 1)) + o3 * (F.f k (x 6) - F.f k (x 1)) := by
  unfold wN
  rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

theorem w_f0 (F : S0xFac 9 s0x_S24 x) (ho : 0 < o3) : ⟪F.N 0, wN x o3⟫ < 0 := by
  rw [fw, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]
  nlinarith [mul_pos ho (neg_pos.2 (F.neg 0 6 (by decide)))]

theorem w_f1 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, wN x o3⟫ = 0 := by
  rw [fw, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]; ring

theorem w_f4 (F : S0xFac 9 s0x_S24 x) (ho : 0 < o3) : 0 < ⟪F.N 4, wN x o3⟫ := by
  rw [fw, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
  nlinarith [neg_pos.2 (F.neg 4 1 (by decide))]

theorem w_f5 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, wN x o3⟫ < 0 := by
  rw [fw, F.zero 5 1 (by decide), F.zero 5 6 (by decide)]
  linarith [F.neg 5 0 (by decide)]

theorem w_f2 (F : S0xFac 9 s0x_S24 x) (h : YCham x s t o3 o4 o5) : ⟪F.N 2, wN x o3⟫ < 0 := by
  have e := TailR0Cells.fac_eval_Yf F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e
  have e5 := h.e5
  have hc := h.pc5
  have key : Yf x 5 2 * ((F.f 2 (x 6) - F.f 2 (x 1)) - o5 * F.f 2 (x 1)) = 0 := by
    linear_combination (-1) * e + F.f 2 (x 1) * e5
  have k2 : F.f 2 (x 6) - F.f 2 (x 1) = o5 * F.f 2 (x 1) := by
    have := (mul_eq_zero.1 key).resolve_left hc.ne'
    linarith
  rw [fw, F.zero 2 0 (by decide), k2]
  have v := F.neg 2 1 (by decide)
  nlinarith [mul_pos (neg_pos.2 v) (sub_pos.2 h.p35)]

theorem w_f7 (F : S0xFac 9 s0x_S24 x) (h : YCham x s t o3 o4 o5) (hr : Yf x 3 2 = 1) :
    ⟪F.N 7, wN x o3⟫ = 0 := by
  have e := TailR0Cells.fac_eval_Yf F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide), hr] at e
  have hq : Yf x 3 1 = o3 * Yf x 3 0 := by have := h.e3; rw [hr] at this; linarith
  have hp := h.pa3
  have key : Yf x 3 0 * ((F.f 7 (x 0) - F.f 7 (x 1)) + o3 * (0 - F.f 7 (x 1))) = 0 := by
    rw [hq] at e
    linear_combination (-1) * e
  have := (mul_eq_zero.1 key).resolve_left hp.ne'
  rw [fw, F.zero 7 6 (by decide)]
  exact this

theorem w_f8 (F : S0xFac 9 s0x_S24 x) (h : YCham x s t o3 o4 o5) (hr : Yf x 3 2 = 1)
    (hc : Yf x 4 2 ≤ 1) : 0 < ⟪F.N 8, wN x o3⟫ := by
  have e3 := TailR0Cells.fac_eval_Yf F 8 3
  have e4 := TailR0Cells.fac_eval_Yf F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide), hr] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  have hq : Yf x 3 1 = o3 * Yf x 3 0 := by have := h.e3; rw [hr] at this; linarith
  have hp := h.pa3
  have v := neg_pos.2 (F.neg 8 1 (by decide))
  set v8 := F.f 8 (x 1) with hv8
  set u0 := F.f 8 (x 0) - v8 with hu0
  set u2 := F.f 8 (x 2) - v8 with hu2
  have r3 : Yf x 3 0 * (u0 + o3 * u2) = 0 := by
    rw [hq] at e3
    linear_combination (-1) * e3
  have r3' : u0 + o3 * u2 = 0 := (mul_eq_zero.1 r3).resolve_left hp.ne'
  have k4 : (Yf x 4 1 - o3 * Yf x 4 0) * u2 = (1 - Yf x 4 2) * (-v8) := by
    have : u0 = -(o3 * u2) := by linarith
    rw [this] at e4
    linear_combination (-1) * e4
  have hb := h.c3'
  have hu : u2 ≤ 0 := by
    by_contra hn
    push Not at hn
    nlinarith [mul_pos (sub_pos.2 hb) hn, mul_nonneg (sub_nonneg.2 hc) v.le]
  rw [fw]
  have : F.f 8 (x 0) - F.f 8 (x 1) = u0 := rfl
  rw [this, F.zero 8 6 (by decide)]
  nlinarith [mul_pos h.po3 v, mul_nonneg h.po3.le (neg_nonneg.2 hu)]

/-! ### L719a -/

def c0536 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

theorem cyc0536 : S0xCycUD s0x_S24 c0536 {3, 4, 8} {0, 1, 2, 5, 6, 7} := by decide

/-! ### L719b -/

end Minimality.TailFacetTieN17
