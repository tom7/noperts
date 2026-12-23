module

public import Minimality.A81

@[expose] public section

set_option autoImplicit false

namespace Minimality.A85

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72 Minimality.A80 Minimality.A81

variable {x : Fin 7 → ℝ³}

/-- W > 0 forces `a < 1` and `a < p` (Astra A81 sec. 1b), given `p < 1`, `K8 <= 0`, `d + f >= 1`, `p + r > 1`. -/
theorem pureW {s t a d c f p r : ℝ} (hs : 0 < s) (ht : 0 < t) (hs1 : s < 1)
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hr : r = s * c + t * f)
    (p0 : 0 < p) (c0 : 0 < c) (f0 : 0 < f) (hdf : 1 ≤ d + f) (hpr : 1 < p + r) (hr1 : r ≤ 1)
    (hK : p * (1 - c) - a * (1 - r) ≤ 0) (hW : 0 < (1 - a) * f - (1 - d) * c) (hp1 : p < 1) :
    a < 1 ∧ a < p := by
  have hα : a < 1 := by
    by_contra h; push Not at h
    have hβ : 1 - d < 0 := by nlinarith only [mul_nonneg (sub_nonneg.2 h) f0.le, mul_pos c0 c0, h, f0, hs, hW, hs1, c0]
    linarith only [mul_nonneg (sub_nonneg.2 h) hs.le, mul_pos ht (neg_pos.2 hβ), hp, hp1, h, hs,
      ht, hβ]
  refine ⟨hα, ?_⟩
  have hq : f * (p - a) - (1 - d) * (c - r) = (1 - s) * ((1 - a) * f - (1 - d) * c) := by
    subst hp hr; ring
  have hpa : p - a = (1 - a) * (1 - s) - t * (1 - d) := by subst hp; ring
  by_contra hle; push Not at hle
  rcases le_or_gt (1 - d) 0 with hb | hb
  · linarith only [mul_pos (sub_pos.2 hα) (sub_pos.2 hs1), mul_nonneg ht.le (neg_nonneg.2 hb), hp, hle, hα, hs1, ht, hb]
  · have h5 : (p - a) * (1 - r) ≤ p * (c - r) := by linarith only [hK]
    have h1 := mul_pos p0 (mul_pos (sub_pos.2 hs1) hW)
    have h2 : 0 ≤ (a - p) * (p * f - (1 - d) * (1 - r)) := by
      apply mul_nonneg (by linarith)
      linarith only [mul_pos hb (show 0 < p + r - 1 by linarith),
        mul_nonneg hb.le (show 0 ≤ f - (1 - d) by linarith),
        mul_nonneg p0.le (show 0 ≤ f - (1 - d) by linarith), hpr, hdf, hb, p0]
    nlinarith only [mul_nonneg hb.le (sub_nonneg.2 h5), h2, hb, h5, hs, h1, hs1, p0, hq]

end Minimality.A85
