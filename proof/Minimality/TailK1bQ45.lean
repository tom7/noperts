module

public import Minimality.TailK1bClosed
public import Minimality.HeadLeafR
public import Minimality.RDispatch24
public import Minimality.Type24Regions

@[expose] public section

namespace Minimality.TailK1bQ45

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailK2Facts
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailK2Wire Minimality.TailFlipFacet
  Minimality.Frame Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.TailK1bCert
  Minimality.TailK1Facts Minimality.TailK1bClosed

/-- Pure core: `s < 1` on K1b. -/
theorem s_lt_one_core {s t a c f p r : ℝ} (ht : 0 < t) (ha : 0 < a) (hc : 0 < c)
    (hf : 0 < f) (hr : r < 1) (hre : r = s * c + t * f) (hpa : a < p)
    (hC : 0 < p * (c - 1) + a * (1 - r)) : s < 1 := by
  by_contra h
  push Not at h
  have hcr : c < r := by
    rw [hre]; nlinarith [mul_pos ht hf, mul_nonneg hc.le (sub_nonneg.2 h)]
  nlinarith [mul_pos (sub_pos.2 hpa) (sub_pos.2 (hcr.trans hr)), mul_pos ha (sub_pos.2 hcr)]

/-- Pure core: `a ≤ 1` data: if `a > 1` then `d > 1`. -/
theorem d_gt_one_core {s t a d p : ℝ} (ht : 0 < t) (hs1 : s < 1) (hpa : a < p)
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (h : 1 < a) : 1 < d := by
  by_contra hd
  push Not at hd
  nlinarith [mul_nonneg ht.le (sub_nonneg.2 hd), mul_pos (sub_pos.2 h) (sub_pos.2 hs1)]

theorem frame_rows {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (frameY x 1 0 2 6) s t) :
    frameY x 1 0 2 6 3 0 = 1 + s * (frameY x 1 0 2 6 4 0 - 1) + t * (frameY x 1 0 2 6 5 0 - 1) ∧
    frameY x 1 0 2 6 3 2 = s * frameY x 1 0 2 6 4 2 + t * frameY x 1 0 2 6 5 2 := by
  have hx := H.hx3
  have e0 := congrFun hx 0
  have e2 := congrFun hx 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at e0 e2
  simp at e0 e2
  constructor <;> linarith

theorem s_lt_one_K1b {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F) (hpa : Yf x 4 0 < Yf x 3 0) : s < 1 := by
  have H : Facts (Yf x) s t := C.facts
  have hD := hcl.hD
  rw [Dcls_eq H] at hD
  obtain ⟨-, h2⟩ := frame_rows H
  exact s_lt_one_core C.ht H.p40 H.p42 H.p52 (r_lt_one_of_classC hcl) h2 hpa
    (by nlinarith [hD])

theorem a_le_one_K1b {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hQ : ¬ T24.Q45HalfPred F) (hs1 : s < 1)
    (hpa : Yf x 4 0 < Yf x 3 0) : Yf x 4 0 ≤ 1 := by
  have H : Facts (Yf x) s t := C.facts
  have hE := T24.TailCerts.frameE_det_ne_of_fac F
  obtain ⟨h0, -⟩ := frame_rows H
  by_contra h
  push Not at h
  have hd : 1 < Yf x 5 0 := d_gt_one_core C.ht hs1 hpa h0 h
  apply hQ
  refine T24.Reg.q45HalfPred_of_gt F ?_ ?_
  · rw [← (HeadLeafR.eo hE 4).1]; exact h
  · rw [← (HeadLeafR.eo hE 5).1]; exact hd

theorem tailK1b_closed' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F) (hpa : Yf x 4 0 < Yf x 3 0)
    (hL : 0 ≤ LamD (Yf x)) (hQ : ¬ T24.Q45HalfPred F) :
    IsRupert (Finset.univ.image x) :=
  tailK1b_closed C hcl hpa hL (a_le_one_K1b C hQ (s_lt_one_K1b C hcl hpa) hpa)

end Minimality.TailK1bQ45
