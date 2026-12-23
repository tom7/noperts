module

public import Minimality.TailFacetTieIds
public import Minimality.Chamber24
public import Minimality.OffBandShape
public import Minimality.HeadMirrorMid
public import Minimality.SeamT1Closed
public import Minimality.TailLam2Split
public import Minimality.TailK2Wire
public import Minimality.Type24Chamber

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.TailTauPos

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.Frame
  Minimality.MidAssembly

/-! ### Scalar layer -/
section Scalar
variable {a b c d e f m p q r s t u v w F4 o : ℝ}

theorem J1r (h2 : m + v = 0) (h3 : m + p * u + q * v + r * w = 0)
    (h5 : m + d * u + e * v + f * w = 0) :
    (r * d - p * f) * (m + w) = (d * (q + r - 1) - p * (e + f - 1)) * m := by
  linear_combination d * h3 - p * h5 - (d * q - p * e) * h2

theorem J3r (h2 : m + v = 0) (h3 : m + p * u + q * v + r * w = 0)
    (h5 : m + d * u + e * v + f * w = 0)
    (hd : t * d = p - 1 - s * (a - 1) + t) (he : t * e = q - s * b) (hf : t * f = r - s * c) :
    t * (r * d - p * f) * (m + u) = s * (c * (p + q) - r * (a + b - 1) - c) * m := by
  linear_combination t * (f * q - r * e) * h2 - t * (f * h3 - r * h5)
    + m * (r * hd + r * he + (1 - p - q) * hf)

theorem L_pos (hp : 0 < p) (e3 : q + r - o * p = 1) (h : e + f - o * d < 1) :
    0 < d * (q + r - 1) - p * (e + f - 1) := by
  have : d * (q + r - 1) - p * (e + f - 1) = p * (1 - (e + f - o * d)) := by
    linear_combination d * e3
  rw [this]; exact mul_pos hp (by linarith)

end Scalar

/-! ### Frame layer -/
section Frame
variable {x : Fin 7 → ℝ³}

/-- the facet-6 data in frame coordinates. -/
theorem facet6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ∃ m u v w : ℝ, m < 0 ∧ m + u < 0 ∧ m + w < 0 ∧ m + w = F.f 6 (x 6) ∧
      m + v = 0 ∧
      m + frameY x 1 0 2 6 3 0 * u + frameY x 1 0 2 6 3 1 * v + frameY x 1 0 2 6 3 2 * w = 0 ∧
      m + frameY x 1 0 2 6 5 0 * u + frameY x 1 0 2 6 5 1 * v + frameY x 1 0 2 6 5 2 * w = 0 ∧
      m + frameY x 1 0 2 6 4 0 * u + frameY x 1 0 2 6 4 1 * v + frameY x 1 0 2 6 4 2 * w
        = F.f 6 (x 4) := by
  have aff := Minimality.FacetCell236.affine_f F hs ht hq 6
  have H := Minimality.T24.ResidueRows.facts_of_fac F hs ht hq
  have a2 := aff 2
  have a3 := aff 3
  have a5 := aff 5
  have a4 := aff 4
  rw [F.zero 6 2 (by decide)] at a2
  rw [F.zero 6 3 (by decide)] at a3
  rw [F.zero 6 5 (by decide)] at a5
  have y2 : frameY x 1 0 2 6 2 0 = 0 ∧ frameY x 1 0 2 6 2 1 = 1 ∧ frameY x 1 0 2 6 2 2 = 0 := by
    have := H.hY2; simp [this]
  rw [y2.1, y2.2.1, y2.2.2] at a2
  have n1 := F.neg 6 1 (by decide)
  have n0 := F.neg 6 0 (by decide)
  have n6 := F.neg 6 6 (by decide)
  refine ⟨F.f 6 (x 1), F.f 6 (x 0) - F.f 6 (x 1), F.f 6 (x 2) - F.f 6 (x 1),
    F.f 6 (x 6) - F.f 6 (x 1), n1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · ring
  · linarith [F.zero 6 2 (by decide)]
  · linear_combination -a3
  · linear_combination -a5
  · linear_combination -a4

theorem frame_eqs (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    t * frameY x 1 0 2 6 5 0 = frameY x 1 0 2 6 3 0 - 1
        - s * (frameY x 1 0 2 6 4 0 - 1) + t ∧
    t * frameY x 1 0 2 6 5 1 = frameY x 1 0 2 6 3 1 - s * frameY x 1 0 2 6 4 1 ∧
    t * frameY x 1 0 2 6 5 2 = frameY x 1 0 2 6 3 2 - s * frameY x 1 0 2 6 4 2 := by
  obtain ⟨c0, c1, c2⟩ := Minimality.TailFacetTieIds.frameCoords F hs ht hq
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `W = r d - p f > 0`. -/
theorem W_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hc : Chamber24 x s t) :
    0 < frameY x 1 0 2 6 3 2 * frameY x 1 0 2 6 5 0 - frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 5 2 := by
  obtain ⟨m, u, v, w, hm, hmu, hmw, -, h2, h3, h5, -⟩ := facet6 F hs ht hq
  have hL := L_pos hc.cham.pa3 hc.cham.e3 hc.cham.l236_5
  have J := J1r h2 h3 h5
  by_contra hW
  push Not at hW
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hW hmw.le, mul_pos hL (neg_pos.2 hm)]

/-- `Den = c (p + q) - r (a + b - 1) - c > 0` on the whole hole. -/
theorem den_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hc : Chamber24 x s t) :
    0 < frameY x 1 0 2 6 4 2 * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 1)
      - frameY x 1 0 2 6 3 2 * (frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 1 - 1)
      - frameY x 1 0 2 6 4 2 := by
  obtain ⟨m, u, v, w, hm, hmu, hmw, -, h2, h3, h5, -⟩ := facet6 F hs ht hq
  obtain ⟨hd, he, hf⟩ := frame_eqs F hs ht hq
  have hW := W_pos F hs ht hq hc
  have J := J3r (s := s) (t := t) h2 h3 h5 hd he hf
  by_contra hD
  push Not at hD
  have h1 : s * (frameY x 1 0 2 6 4 2 * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 1)
      - frameY x 1 0 2 6 3 2 * (frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 1 - 1)
      - frameY x 1 0 2 6 4 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le hD
  nlinarith [mul_nonneg_of_nonpos_of_nonpos h1 hm.le,
    mul_pos (mul_pos ht hW) (neg_pos.2 hmu)]

end Frame
end Minimality.TailTauPos
