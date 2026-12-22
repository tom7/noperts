/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.HeadMirrorMid
public import Minimality.TailR0Cells
public import Minimality.GenQuad

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.HeadDiagW

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.T24.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.ChamberAssembly Minimality.TailR0Cells
  Minimality.T24.ResidueRows Minimality.TailK2Wire Minimality.TailSplit Minimality.TailWire
  Minimality.H24K.SAT Minimality.TailR0Wedge Minimality.TailK2Close Minimality.RimCell
  Minimality.T24.TailCerts

/-! ### 1. A306 Lemma 1: Exact shape bounds on `c ≥ 1, e ≥ 1` -/

/-- **A306 Lemma 1:** On `Head` (`q ≤ 1, r ≤ 1, s + t > 1`) with `c ≥ 1, e ≥ 1`:
`s < 1`, `t < 1`, `b < 1`, `f < 1`, `Dcls ≥ 0`, and `n62 ≥ 0`. -/
theorem head_ce_bounds {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    (hc : 1 ≤ Yf x 4 2) (he : 1 ≤ Yf x 5 1) :
    s < 1 ∧ t < 1 ∧ Yf x 4 1 < 1 ∧ Yf x 5 2 < 1 ∧
    0 ≤ Yf x 4 0 * (1 - Yf x 3 2) + Yf x 3 0 * (Yf x 4 2 - 1) ∧
    0 ≤ Yf x 3 0 * (Yf x 5 1 - 1) + (1 - Yf x 3 1) * Yf x 5 0 := by
  have hb_pos : 0 < Yf x 4 1 := H.p41
  have hf_pos : 0 < Yf x 5 2 := H.p52
  have ha_pos : 0 < Yf x 4 0 := H.p40
  have hd_pos : 0 < Yf x 5 0 := H.p50
  have hp_pos : 0 < Yf x 3 0 := H.p30
  have hq_eq : Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := by
    have h := congr_fun H.hx3 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h
    linarith
  have hr_eq : Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
    have h := congr_fun H.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val] at h
    linarith
  have hs1 : s < 1 := by
    have h1 : s * 1 ≤ s * Yf x 4 2 := mul_le_mul_of_nonneg_left hc hs.le
    have h2 : 0 < t * Yf x 5 2 := mul_pos ht hf_pos
    linarith
  have ht1 : t < 1 := by
    have h1 : t * 1 ≤ t * Yf x 5 1 := mul_le_mul_of_nonneg_left he ht.le
    have h2 : 0 < s * Yf x 4 1 := mul_pos hs hb_pos
    linarith
  have hb1 : Yf x 4 1 < 1 := by
    have h1 : t * 1 ≤ t * Yf x 5 1 := mul_le_mul_of_nonneg_left he ht.le
    have hsb : s * Yf x 4 1 < s := by linarith
    by_contra hcon; push Not at hcon
    linarith [mul_le_mul_of_nonneg_left hcon hs.le]
  have hf1 : Yf x 5 2 < 1 := by
    have h1 : s * 1 ≤ s * Yf x 4 2 := mul_le_mul_of_nonneg_left hc hs.le
    have htf : t * Yf x 5 2 < t := by linarith
    by_contra hcon; push Not at hcon
    linarith [mul_le_mul_of_nonneg_left hcon ht.le]
  have hDcls : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) + Yf x 3 0 * (Yf x 4 2 - 1) :=
    add_nonneg (mul_nonneg ha_pos.le (sub_nonneg.2 hr)) (mul_nonneg hp_pos.le (sub_nonneg.2 hc))
  have hn62 : 0 ≤ Yf x 3 0 * (Yf x 5 1 - 1) + (1 - Yf x 3 1) * Yf x 5 0 :=
    add_nonneg (mul_nonneg hp_pos.le (sub_nonneg.2 he)) (mul_nonneg (sub_nonneg.2 hq) hd_pos.le)
  exact ⟨hs1, ht1, hb1, hf1, hDcls, hn62⟩

/-! ### 2. Diagonal frame covector helpers -/

/-! ### 3. A303 Theorem 1: `R(c04625)` and Stieltjes 126-down diagonal closer -/

/-! ### 4. Stieltjes 126-down and `c04625` diagonal closer -/

def c04625 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
theorem c04625_inj : Function.Injective c04625 := by decide
theorem cyc04625 : S0xCycUD s0x_S24 c04625 {3, 6, 7, 8} {0, 1, 2, 4, 5} := by decide

/-! ### 5. A306 Metric-free depth chain at `w = (±ε, 1, -1)` and diagonal closers -/

def c0164 : ZMod 4 → Fin 7 := ![0, 1, 6, 4]
theorem c0164_inj : Function.Injective c0164 := by decide

def c0125 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
theorem c0125_inj : Function.Injective c0125 := by decide

def c01635 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
theorem c01635_inj : Function.Injective c01635 := by decide

def c01234 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
theorem c01234_inj : Function.Injective c01234 := by decide
theorem cyc01234 : S0xCycUD s0x_S24 c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} := by decide

end Minimality.HeadDiagW
