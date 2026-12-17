module

public import Minimality.Chamber24
public import Minimality.TailK1aClose
public import Minimality.R236hb
public import Minimality.A46b

@[expose] public section

set_option autoImplicit false

namespace Minimality.HB

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym

theorem lp_core_hB5chamR (a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5 : ℝ) (pa3 : 0 < a3) (pb4 : 0 < b4)
    (pc5 : 0 < c5) (pb5 : 0 < b5) (ps : 0 < s) (pt : 0 < t) (po5 : 0 < o5)
    (e3 : b3 + c3 - o3 * a3 = 1) (e4 : a4 + c4 - o4 * b4 = 1) (e5 : a5 + b5 - o5 * c5 = 1)
    (qa : a3 - 1 = s * (a4 - 1) + t * (a5 - 1)) (qb : b3 = s * b4 + t * b5)
    (qc : c3 = s * c4 + t * c5) (l046_5 : a5 + c5 - o4 * b5 < 1) (hr : c3 <= 1) :
    0 < a3 * (o3 * (1 - a5) + b5 + c5) := by
  linear_combination 1 * (mul_pos pa3 pc5) + 1 * (mul_pos (mul_pos pb4 pc5) ps) + 1 * (mul_pos (mul_pos pb4 ps) (sub_pos.2 l046_5)) + 1 * (mul_pos (mul_pos pc5 pb5) pt) + 1 * (mul_nonneg ((mul_pos pc5 po5)).le (sub_nonneg.2 hr)) + (-a4 * s - a5 * t + b4 * o4 - c5 * o5 + a3 - a4 + b5 - c4 + s + t) * e3 + (-a3 * o3 - b5 * s + c4 * s + c5 * o5 + c5 * t - a5 + b3 - b5) * e4 + (a3 * o3 + a4 * s + a5 * t - b4 * o4 - b4 * s - b5 * t - a3 + a4 + c4 - s - t) * e5 + (a3 * o3 - b4 * s - b5 * t - c5 * o5 + a5 - c3) * qa + (a4 * s + a5 * t + c5 * o5 - a3 - b5 - s - t + 1) * qb + (-b4 * o4 + a4 - b5 + c4 - 1) * qc

theorem lp_core_hB4chamR (a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5 : ℝ) (pa3 : 0 < a3) (pb4 : 0 < b4)
    (pc5 : 0 < c5) (pc4 : 0 < c4) (ps : 0 < s) (pt : 0 < t) (po4 : 0 < o4)
    (e3 : b3 + c3 - o3 * a3 = 1) (e4 : a4 + c4 - o4 * b4 = 1) (e5 : a5 + b5 - o5 * c5 = 1)
    (qa : a3 - 1 = s * (a4 - 1) + t * (a5 - 1)) (qb : b3 = s * b4 + t * b5)
    (qc : c3 = s * c4 + t * c5) (l025_4 : a4 + b4 - o5 * c4 < 1) (hq : b3 <= 1) :
    0 < a3 * (o3 * (1 - a4) + b4 + c4) := by
  linear_combination 1 * (mul_pos pa3 pb4) + 1 * (mul_pos (mul_pos pb4 pc5) pt) + 1 * (mul_pos (mul_pos pb4 pc4) ps) + 1 * (mul_nonneg ((mul_pos pb4 po4)).le (sub_nonneg.2 hq)) + 1 * (mul_pos (mul_pos pc5 pt) (sub_pos.2 l025_4)) + (-b4 * o4 + c4) * e3 + (a3 * o3 - c3) * e4 + (-c4 * t) * e5 + (-c4) * qa + (-c4) * qb + (a4 - 1) * qc

theorem hB_of_core {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) :
    0 < ⟪F.N 7, x 4 - x 0⟫ ∧ 0 < ⟪F.N 7, x 5 - x 0⟫ := by
  have h := (chamber24_of_hole hCR).cham
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  obtain ⟨y40, y41, y42⟩ := TailK1aClose.yf_obl F 4
  obtain ⟨y50, y51, y52⟩ := TailK1aClose.yf_obl F 5
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hr' : oblX6 x 3 ≤ 1 := by rw [← y32]; exact hr
  have hq'' : frameY x 1 0 2 6 3 1 ≤ 1 := hq
  have hr'' : frameY x 1 0 2 6 3 2 ≤ 1 := hr
  have d5 := lp_core_hB5chamR _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.pa3 h.pb4 h.pc5 h.pb5 h.ps h.pt h.po5
    h.e3 h.e4 h.e5 h.qa h.qb h.qc h.l046_5 hr''
  have d4 := lp_core_hB4chamR _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.pa3 h.pb4 h.pc5 h.pc4 h.ps h.pt h.po4
    h.e3 h.e4 h.e5 h.qa h.qb h.qc h.l025_4 hq''
  refine ⟨(R236hb.hB_iff F 4).2 ?_, (R236hb.hB_iff F 5).2 ?_⟩
  · have := pos_of_mul_pos_right d4 h.pa3.le
    have e0 : frameY x 1 0 2 6 4 0 = oblX0 x 4 := y40
    have e1 : frameY x 1 0 2 6 4 1 = oblX2 x 4 := y41
    have e2 : frameY x 1 0 2 6 4 2 = oblX6 x 4 := y42
    rw [e0, e1, e2] at this; exact this
  · have := pos_of_mul_pos_right d5 h.pa3.le
    have e0 : frameY x 1 0 2 6 5 0 = oblX0 x 5 := y50
    have e1 : frameY x 1 0 2 6 5 1 = oblX2 x 5 := y51
    have e2 : frameY x 1 0 2 6 5 2 = oblX6 x 5 := y52
    rw [e0, e1, e2] at this; exact this

theorem res236W_of' (B : Wire60.BoxP)
    (hK3 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → B x F →
      Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → ∀ Z : ℝ³,
      ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5 → ⟪x 2 - x 1, Z⟫ = 1 →
      ⟪x 6 - x 1, Z⟫ = 1 → ⟪F.N 5, Z⟫ < 0 → False)
    (hRem : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → B x F →
      Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → 0 ≤ ⟪F.N 3, V126 x⟫ → ∀ Z : ℝ³,
      ⟪x 0 - x 1, Z⟫ = max ((1 - oblX2 x 4 - oblX6 x 4) / oblX0 x 4)
        ((1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) → ⟪x 2 - x 1, Z⟫ = 1 → ⟪x 6 - x 1, Z⟫ = 1 →
      (⟪F.N 5, Z⟫ < 0 ∨ 0 ≤ ⟪F.N 3, Z⟫) → False) :
    Wire60.Res236W B :=
  A46b.res236W_of B (fun _ _ _ _ hCR _ hq hr _ => hB_of_core hCR hq hr) hK3 hRem

end Minimality.HB
