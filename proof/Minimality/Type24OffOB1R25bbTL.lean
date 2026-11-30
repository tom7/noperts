module

public import Minimality.Type24OffOB1R25bbN7
public import Minimality.Type24OffOB1R25bbHA
public import Minimality.Type24OffOB1R25bbB57

/-!
# Type 24 off-`OB1`, R25bb corner: the t-line implications E2 and F1 (job R25BB-TL)

nopert229 notes/R25BBL-SPEC.md, section 19.4.
* `r25bbl_tline_pos_E2`: `Q > 0`, `0 ≤ L20` give the `N4` letter of `BBMLet_b3`
  (`0 < ⟪N4, bbm_n x 0 2 1⟫`), from `r25bbl_C1'` (needs `prem`).
* `r25bbl_tline_neg_F1`: `Q < 0` and not the B7 depth letters `L24 ∧ (L20 ∨ L26)` give the `N7` letter of
  `BBMLet_b3`.  `¬K23` is not needed: failure of B7A already forces `r25bbl_L20 F ≤ 0`, and
  `r25bbl_N7_letter` covers that.
-/

@[expose] public section


open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.OSpec

open Minimality.T24.Mer

variable {x : Fin 7 → ℝ³}

/-- **E2**: `R25bb`, `Q > 0`, `0 ≤ L20` give the `N4` letter of `BBMLet_b3`. -/
theorem r25bbl_tline_pos_E2 (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : 0 < ⟪x 3 - x 4, x 3 - x 5⟫) (hL : 0 ≤ r25bbl_L20 F) (α β γ : ℝ)
    (hx1 : x 1 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + γ • (x 6 - x 4))
    (hprem : F.f 5 (x 5) ≤ F.f 5 (x 0)) :
    0 < ⟪F.N 4, bbm_n x 0 2 1⟫ := by
  have h := r25bbl_C1' F h4 h5 hra hb he hr5 hQ hL α β γ hx1 hprem
  unfold bbm_n
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 4 1 0,
    F.inner_sub 4 2 0]
  linarith [h, mul_comm (F.f 4 (x 2) - F.f 4 (x 0)) ⟪x 1 - x 0, x 2 - x 0⟫]

set_option maxHeartbeats 1600000 in
/-- **F1**: `R25bb`, `Q < 0` and failure of the B7 depth letters at `w7` give `N7` of `BBMLet_b3`. -/
theorem r25bbl_tline_neg_F1 (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : ⟪x 3 - x 4, x 3 - x 5⟫ < 0)
    (hB7 : ¬ (⟪x 2, r25bbl_w7 F⟫ < ⟪x 4, r25bbl_w7 F⟫ ∧
      (⟪x 2, r25bbl_w7 F⟫ < ⟪x 0, r25bbl_w7 F⟫ ∨ ⟪x 2, r25bbl_w7 F⟫ < ⟪x 6, r25bbl_w7 F⟫)))
    (α β γ : ℝ)
    (hx1 : x 1 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + γ • (x 6 - x 4))
    (hprem : F.f 5 (x 5) ≤ F.f 5 (x 0)) :
    0 < ⟪F.N 7, bbm_n x 0 2 1⟫ := by
  obtain ⟨s, t, r, c2, c6, c8, hs, ht, hst, hdec, hρ1, e25', hc2, hc6, hc8, q2, q6, q8, hQC, E1, E2,
    hG8, hG6⟩ := r25bbl_base F h4 h5 hra hb he hr5
  have e25 : x 2 - x 5 = (1 + r) • (x 6 - x 4) := e25'
  generalize hρd : 1 + r = ρ at hρ1 e25
  have hg8w : ⟪x 4 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h4
  have hg6w : ⟪x 5 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h5
  have hex : x 2 - x 0 = (x 5 - x 0) + ρ • (x 6 - x 4) := by rw [← e25]; abel
  have hee : ⟪x 2 - x 0, x 2 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ + ρ ^ 2 * ⟪x 6 - x 4, x 6 - x 4⟫ := by
    rw [hex, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hg6w, h5]
    ring
  have hew : ⟪x 2 - x 0, x 6 - x 4⟫ = ρ * ⟪x 6 - x 4, x 6 - x 4⟫ := by
    rw [hex, inner_add_left, real_inner_smul_left, hg6w]; ring
  have hg8e : ⟪x 4 - x 0, x 2 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hex, inner_add_right, real_inner_smul_right, hg8w]; ring
  have hC : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.mpr hc) (show (0:ℝ) ≤ s + t - 1 by linarith)]
  have u4pos : 0 < -F.f 7 (x 4) := by linarith [F.neg 7 4 (by decide)]
  have hL20 : r25bbl_L20 F = ρ * ⟪x 6 - x 4, x 6 - x 4⟫ * (-F.f 7 (x 0)) -
      (⟪x 5 - x 0, x 5 - x 0⟫ + ρ ^ 2 * ⟪x 6 - x 4, x 6 - x 4⟫) * (-F.f 7 (x 4)) := by
    have i1 : ⟪x 0 - x 2, x 2 - x 0⟫ = -(⟪x 5 - x 0, x 5 - x 0⟫ + ρ ^ 2 * ⟪x 6 - x 4, x 6 - x 4⟫) := by
      rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left, hee]
    have i2 : ⟪x 0 - x 2, x 6 - x 4⟫ = -(ρ * ⟪x 6 - x 4, x 6 - x 4⟫) := by
      rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left, hew]
    unfold r25bbl_L20
    rw [i1, i2, F.zero 7 2 (by decide)]
    ring
  have dA : ⟪x 2, r25bbl_w7 F⟫ - ⟪x 0, r25bbl_w7 F⟫ = -r25bbl_L20 F := by
    rw [← inner_sub_left, r25bbl_w7_inner, hee, hew, hL20]; ring
  have dB : ⟪x 4, r25bbl_w7 F⟫ - ⟪x 0, r25bbl_w7 F⟫ = (-F.f 7 (x 4)) * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [← inner_sub_left, r25bbl_w7_inner, hg8e, hg8w]; ring
  have hL : r25bbl_L20 F ≤ 0 := by
    rw [not_and_or, not_or] at hB7 
    rcases hB7 with h | ⟨h, -⟩
    · push Not at h
      nlinarith [mul_pos u4pos hC]
    · push Not at h
      linarith
  exact r25bbl_N7_letter F h4 h5 hra hb he hr5 (Or.inl hL) α β γ hx1 hprem

end Minimality.T24.OSpec
