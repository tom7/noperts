module

public import Minimality.Type24OffOB1R25bbHA
public import Minimality.Type24OffOB1R25bbK23
public import Minimality.Type24OffOB1BBM

/-!
# Type 24 off-`OB1`, R25bb corner: the `N7` letter of `BBMLet_b3` (job R25BB-N7)

nopert229 notes/R25BBL-SPEC.md, section 16.3 (2).  `r25bbl_N7_letter`: on R25bb (literals and `prem`
`f5(x5) ≤ f5(x0)`), `L20 ≤ 0`, or `Q > 0` with `L36 ≤ 0`, gives `0 < ⟪N7, bbm_n x 0 2 1⟫`, by the identity
`(s+t-1) N7 = U4 [α (s + t ρ)(R + K (ρ - 1)) + Δ ((s+t-1) G6 - K (s + ρ (1 - s)))]` (`r25bbl_N7_core`).  The spec's
form "Q < 0 and not K23" is false (counterexample in the job report); not B7A implies `L20 ≤ 0`, so it is covered.
-/

@[expose] public section


open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.OSpec

open Minimality.T24.Mer

variable {x : Fin 7 → ℝ³}

/-- `Q > 0` forces `s ≥ 1` (`C = ⟪g8, g6⟫ < 0`). -/
theorem r25bbl_one_le_s {s t C G8 Q : ℝ} (hQC : Q = C * (1 - s - t)) (hQp : 0 < Q) (hst : 1 < s + t)
    (E1 : (1 - s) * G8 = t * C) (hG8 : 0 < G8) (ht : 0 < t) : 1 ≤ s := by
  have hC : C < 0 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hc (by linarith : (0:ℝ) ≤ s + t - 1)]
  by_contra hc; push Not at hc
  nlinarith [mul_pos (sub_pos.mpr hc) hG8, mul_neg_of_pos_of_neg ht hC]

/-- `L20 ≤ 0` gives the `hLq` form. -/
theorem r25bbl_Lq_of_L20 {s t ρ G6 W U0 U4 : ℝ} (hσ : 0 < s + t - 1) (hU4 : 0 < U4)
    (hu : U0 * (s + t - 1) = U4 * (s + t * ρ))
    (hL : -(U4 * (G6 + ρ * (ρ * W))) + U0 * (ρ * W) ≤ 0) :
    0 ≤ (s + t - 1) * G6 - ρ * W * (s + ρ * (1 - s)) := by
  have h1 : (s + t - 1) * (-(U4 * (G6 + ρ * (ρ * W))) + U0 * (ρ * W)) =
      -U4 * ((s + t - 1) * G6 - ρ * W * (s + ρ * (1 - s))) := by
    linear_combination (ρ * W) * hu
  have h2 : (s + t - 1) * (-(U4 * (G6 + ρ * (ρ * W))) + U0 * (ρ * W)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hσ.le hL
  rw [h1] at h2
  by_contra hc; push Not at hc
  nlinarith [mul_pos hU4 (neg_pos.mpr hc)]

/-- `L36 ≤ 0` with `s ≥ 1` gives the `hLq` form. -/
theorem r25bbl_Lq_of_L36 {s t ρ G6 C W : ℝ} (hs : 1 ≤ s) (hρ : 0 < ρ) (hW : 0 < W)
    (E2 : (1 - t) * G6 = s * C) (hL : ρ * W + (1 - s) * C - t * G6 ≤ 0) :
    0 ≤ (s + t - 1) * G6 - ρ * W * (s + ρ * (1 - s)) := by
  have h1 : s * (ρ * W + (1 - s) * C - t * G6) = s * (ρ * W) - (s + t - 1) * G6 := by
    linear_combination (s - 1) * E2
  have h2 : s * (ρ * W) ≤ (s + t - 1) * G6 := by
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℝ) ≤ s) hL
    linarith
  have h3 : 0 ≤ ρ * W * (ρ * (s - 1)) := by
    have : 0 ≤ ρ * W := (mul_pos hρ hW).le
    positivity
  nlinarith [h3]

/-- Pure-real core of the N7 letter.  `U0 = -f7 x0`, `U4 = -f7 x4`, `Δ = γ - ρβ - α`, `K = ρ W`. -/
theorem r25bbl_N7_core {s t ρ α β γ G6 C W U0 U4 : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hρ : 0 < ρ)
    (hW : 0 < W) (hU4 : 0 < U4) (hu : U0 * (s + t - 1) = U4 * (s + t * ρ))
    (E2 : (1 - t) * G6 = s * C) (hα : 0 < α) (hDa : ρ * β - γ + α < 0)
    (hLq : 0 ≤ (s + t - 1) * G6 - ρ * W * (s + ρ * (1 - s))) :
    0 < (G6 + ρ ^ 2 * W) * (α * (U0 - U4) + β * (U0 - ρ * U4) + γ * U4) -
      (α * C + β * G6 + γ * (ρ * W)) * U0 := by
  have hσ : 0 < s + t - 1 := by linarith
  have hsne : s ≠ 0 := hs.ne'
  have hC : C = (1 - t) * G6 / s := by field_simp; linarith
  have hU0 : U0 = U4 * (s + t * ρ) / (s + t - 1) := by field_simp; linarith
  have hΔp : 0 < γ - ρ * β - α := by linarith
  have hKp : 0 < ρ * W := mul_pos hρ hW
  have hRK : 0 < (s + t - 1) * G6 / s + ρ * W * (ρ - 1) := by
    have e : s * ((s + t - 1) * G6 / s) = (s + t - 1) * G6 := by field_simp
    have : 0 < s * ((s + t - 1) * G6 / s + ρ * W * (ρ - 1)) := by
      rw [mul_add, e]; nlinarith [mul_pos hKp hρ]
    exact pos_of_mul_pos_right this hs.le
  have hstp : 0 < s + t * ρ := by nlinarith [mul_pos ht hρ]
  have key : (s + t - 1) * ((G6 + ρ ^ 2 * W) * (α * (U0 - U4) + β * (U0 - ρ * U4) + γ * U4) -
      (α * C + β * G6 + γ * (ρ * W)) * U0) =
      U4 * (α * (s + t * ρ) * ((s + t - 1) * G6 / s + ρ * W * (ρ - 1)) +
        (γ - ρ * β - α) * ((s + t - 1) * G6 - ρ * W * (s + ρ * (1 - s)))) := by
    rw [hC, hU0]; field_simp; ring
  have hpos : 0 < U4 * (α * (s + t * ρ) * ((s + t - 1) * G6 / s + ρ * W * (ρ - 1)) +
        (γ - ρ * β - α) * ((s + t - 1) * G6 - ρ * W * (s + ρ * (1 - s)))) := by
    have h1 : 0 < α * (s + t * ρ) * ((s + t - 1) * G6 / s + ρ * W * (ρ - 1)) :=
      mul_pos (mul_pos hα hstp) hRK
    have h2 := mul_nonneg hΔp.le hLq
    exact mul_pos hU4 (by linarith)
  rw [← key] at hpos
  exact pos_of_mul_pos_right hpos hσ.le

set_option maxHeartbeats 1600000 in
/-- **The N7 letter of `BBMLet_b3` from `L20 ≤ 0`** (both signs of `Q`; no `K23` hypothesis).
`⟪N7, bbm_n x 0 2 1⟫ > 0` from the R25bb literals, `x1 - x0 = α g8 + β g6 + γ w`, `prem`
(`f5(x5) ≤ f5(x0)`) and `r25bbl_L20 F ≤ 0`. -/
theorem r25bbl_N7_letter (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hL : r25bbl_L20 F ≤ 0 ∨ (0 < ⟪x 3 - x 4, x 3 - x 5⟫ ∧ ⟪x 6 - x 3, x 2 - x 0⟫ ≤ 0))
    (α β γ : ℝ)
    (hx1 : x 1 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + γ • (x 6 - x 4))
    (hprem : F.f 5 (x 5) ≤ F.f 5 (x 0)) :
    0 < ⟪F.N 7, bbm_n x 0 2 1⟫ := by
  obtain ⟨s, t, r, c2, c6, c8, hs, ht, hst, hdec, hρ1, e25', hc2, hc6, hc8, q2, q6, q8, hQC, E1, E2,
    hG8, hG6⟩ := r25bbl_base F h4 h5 hra hb he hr5
  have e25 : x 2 - x 5 = (1 + r) • (x 6 - x 4) := e25'
  generalize hρd : 1 + r = ρ at hρ1 e25
  have hρ : 0 < ρ := hρ1
  have hw : x 6 - x 4 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have hW : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := real_inner_self_pos.mpr hw
  have hg8w : ⟪x 4 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h4
  have hg6w : ⟪x 5 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h5
  have v3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0:ℝ) • (x 6 - x 4) := by
    rw [hdec]; module
  have hx2 : x 2 - x 0 = (0:ℝ) • (x 4 - x 0) + (1:ℝ) • (x 5 - x 0) + ρ • (x 6 - x 4) := by
    rw [show x 2 - x 0 = (x 2 - x 5) + (x 5 - x 0) by abel, e25]; module
  have hex : x 2 - x 0 = (x 5 - x 0) + ρ • (x 6 - x 4) := by rw [← e25]; abel
  have hne : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
    by_contra h
    push Not at h
    apply ViewGen.sub_ne_zero_of_ne F (show (1:Fin 7) ≠ 0 by decide)
    rw [hx1, h.1, h.2.1, h.2.2]; simp
  -- facet 0 (012)
  have k00 := F.zero 0 0 (by decide)
  have k01 := F.zero 0 1 (by decide)
  have k02 := F.zero 0 2 (by decide)
  have n04 := F.neg 0 4 (by decide)
  have n05 := F.neg 0 5 (by decide)
  have n06 := F.neg 0 6 (by decide)
  have h0a : α * F.f 0 (x 4) + β * F.f 0 (x 5) + γ * (F.f 0 (x 6) - F.f 0 (x 4)) = 0 := by
    have e := F.inner_sub 0 1 0
    rw [hx1, r25bbl_coordsF, k01, k00] at e
    linear_combination e
  have h0b : F.f 0 (x 5) + ρ * (F.f 0 (x 6) - F.f 0 (x 4)) = 0 := by
    have e := F.inner_sub 0 2 0
    rw [hx2, r25bbl_coordsF, k02, k00] at e
    linear_combination e
  -- facet 1 (016)
  have k10 := F.zero 1 0 (by decide)
  have k11 := F.zero 1 1 (by decide)
  have k16 := F.zero 1 6 (by decide)
  have n12 := F.neg 1 2 (by decide)
  have n15 := F.neg 1 5 (by decide)
  have h1a : α * F.f 1 (x 4) + β * F.f 1 (x 5) + γ * (F.f 1 (x 6) - F.f 1 (x 4)) = 0 := by
    have e := F.inner_sub 1 1 0
    rw [hx1, r25bbl_coordsF, k11, k10] at e
    linear_combination e
  have h1b : F.f 1 (x 4) + (F.f 1 (x 6) - F.f 1 (x 4)) = 0 := by linear_combination k16
  have h1c : F.f 1 (x 5) + ρ * (F.f 1 (x 6) - F.f 1 (x 4)) < 0 := by
    have e := F.inner_sub 1 2 0
    rw [hx2, r25bbl_coordsF, k10] at e
    nlinarith
  -- facet 5 (126)
  have k51 := F.zero 5 1 (by decide)
  have k52 := F.zero 5 2 (by decide)
  have k56 := F.zero 5 6 (by decide)
  have n50 := F.neg 5 0 (by decide)
  have e1 : (F.f 5 (x 4) - F.f 5 (x 0)) + (F.f 5 (x 6) - F.f 5 (x 4)) = -F.f 5 (x 0) := by
    linear_combination k56
  have e2 : (F.f 5 (x 5) - F.f 5 (x 0)) + ρ * (F.f 5 (x 6) - F.f 5 (x 4)) = -F.f 5 (x 0) := by
    have e := F.inner_sub 5 2 0
    rw [hx2, r25bbl_coordsF, k52] at e
    linear_combination e
  have e3 : α * (F.f 5 (x 4) - F.f 5 (x 0)) + β * (F.f 5 (x 5) - F.f 5 (x 0)) +
      γ * (F.f 5 (x 6) - F.f 5 (x 4)) = -F.f 5 (x 0) := by
    have e := F.inner_sub 5 1 0
    rw [hx1, r25bbl_coordsF, k51] at e
    linear_combination e
  have hB : F.f 5 (x 5) - F.f 5 (x 0) ≤ 0 := by linarith
  obtain ⟨hα, hD, hDa⟩ := r25bbl_sign_real hρ h0a h0b n04 n05 (by linarith [n06])
    h1a h1b h1c n15 n50 e1 e2 e3 hB hne
  -- facet 7 (236)
  have k72 := F.zero 7 2 (by decide)
  have k73 := F.zero 7 3 (by decide)
  have k76 := F.zero 7 6 (by decide)
  have n74 := F.neg 7 4 (by decide)
  have e2' := F.inner_sub 7 2 0
  rw [hx2, r25bbl_coordsF, k72, k76] at e2'
  have e3' := F.inner_sub 7 3 0
  rw [v3, r25bbl_coordsF, k73] at e3'
  have e1' := F.inner_sub 7 1 0
  rw [hx1, r25bbl_coordsF] at e1'
  have hu : (-F.f 7 (x 0)) * (s + t - 1) = (-F.f 7 (x 4)) * (s + t * ρ) := by
    linear_combination e3' - t * e2'
  have u4pos : 0 < -F.f 7 (x 4) := by linarith
  -- inner products
  have hee : ⟪x 2 - x 0, x 2 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ + ρ ^ 2 * ⟪x 6 - x 4, x 6 - x 4⟫ := by
    rw [hex]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hg6w, ← real_inner_comm (x 6 - x 4) (x 5 - x 0)]
    ring
  have hme : ⟪x 1 - x 0, x 2 - x 0⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ +
      γ * (ρ * ⟪x 6 - x 4, x 6 - x 4⟫) := by
    rw [hx1, hex]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    simp only [h5, hg8w, hg6w]
    ring
  have h5v : F.f 7 (x 5) - F.f 7 (x 0) = (-F.f 7 (x 0)) - ρ * (-F.f 7 (x 4)) := by
    linarith
  have E1v : F.f 7 (x 1) - F.f 7 (x 0) = α * ((-F.f 7 (x 0)) - (-F.f 7 (x 4))) +
      β * ((-F.f 7 (x 0)) - ρ * (-F.f 7 (x 4))) + γ * (-F.f 7 (x 4)) := by
    rw [h5v, k76] at e1'
    linear_combination -e1'
  have E2v : F.f 7 (x 2) - F.f 7 (x 0) = -F.f 7 (x 0) := by rw [k72]; ring
  have hN : ⟪F.N 7, bbm_n x 0 2 1⟫ =
      (⟪x 5 - x 0, x 5 - x 0⟫ + ρ ^ 2 * ⟪x 6 - x 4, x 6 - x 4⟫) *
        (α * ((-F.f 7 (x 0)) - (-F.f 7 (x 4))) + β * ((-F.f 7 (x 0)) - ρ * (-F.f 7 (x 4))) +
          γ * (-F.f 7 (x 4))) -
      (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ +
        γ * (ρ * ⟪x 6 - x 4, x 6 - x 4⟫)) * (-F.f 7 (x 0)) := by
    unfold bbm_n
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 7 1 0,
      F.inner_sub 7 2 0, hee, hme, E1v, E2v]
  rw [hN]
  have hLq : 0 ≤ (s + t - 1) * ⟪x 5 - x 0, x 5 - x 0⟫ -
      ρ * ⟪x 6 - x 4, x 6 - x 4⟫ * (s + ρ * (1 - s)) := by
    rcases hL with hL | ⟨hQp, hL⟩
    · refine r25bbl_Lq_of_L20 (by linarith) u4pos hu ?_
      unfold r25bbl_L20 at hL
      have i1 : ⟪x 0 - x 2, x 2 - x 0⟫ = -⟪x 2 - x 0, x 2 - x 0⟫ := by
        rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left]
      have i2 : ⟪x 0 - x 2, x 6 - x 4⟫ = -(ρ * ⟪x 6 - x 4, x 6 - x 4⟫) := by
        rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left, hex]
        simp only [inner_add_left, real_inner_smul_left, hg6w]
        ring
      rw [i1, i2, k72, hee] at hL
      nlinarith [hL]
    · have hs1 : 1 ≤ s := r25bbl_one_le_s hQC hQp hst E1 hG8 ht
      refine r25bbl_Lq_of_L36 hs1 hρ hW E2 ?_
      have i3 : ⟪x 6 - x 3, x 2 - x 0⟫ = ρ * ⟪x 6 - x 4, x 6 - x 4⟫ +
          (1 - s) * ⟪x 4 - x 0, x 5 - x 0⟫ - t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
        rw [show x 6 - x 3 = (1 - s) • (x 4 - x 0) + (-t) • (x 5 - x 0) + (1:ℝ) • (x 6 - x 4) by
          rw [show x 6 - x 3 = (x 6 - x 4) + (x 4 - x 0) - (x 3 - x 0) by abel, hdec]; module, hex]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
        simp only [h5, hg8w, hg6w]
        ring
      rw [i3] at hL
      exact hL
  exact r25bbl_N7_core hs ht hst hρ hW u4pos hu E2 hα hDa hLq

end Minimality.T24.OSpec
