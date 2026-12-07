/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24CollarWire

@[expose] public section

/-!
# Collar cover with non-strict `g1` (`Type24CollarWireG1`)

`collar_i2_a3gt1_core'/_tree'/_piv'` need only `0 <= g1` (`a2 <= t` in frame Z; `g3 > 0` carries the
strictness), and `collar_cover_final'` takes `F.f 4 (x 3) <= F.f 4 (x 2)`.  The carried Props are restated
on `CollarPre''` (non-strict g1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Minimality.T24.CollarWireG1

open scoped RealInnerProductSpace
open Finset Matrix Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarI1
  Minimality.T24.CollarI1T Minimality.T24.CollarA2T Minimality.T24.TailFinal
  Minimality.T24.TailCollar Minimality.T24.CollarI2 Minimality.T24.CollarA2
  Minimality.T24.CollarA2S Minimality.T24.CollarWire Fz

theorem facet_g1' (d5 a2 b2 t : ℝ) (hd5 : d5 < 0) (h2 : a2 * d5 < 0) (h1 : b2 * d5 < 0)
    (hg : t * d5 ≤ a2 * d5) : 0 < a2 ∧ 0 < b2 ∧ a2 ≤ t := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- Collar i = 2, cell a3 > 1, frame Z, from the named facts. -/
theorem collar_i2_a3gt1_core' (p : Fz) (G : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, G a b = G b a)
    (hPD : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < ipG G w w)
    (ha3 : 1 < p.a3) (hs0 : 0 < p.s) (ht0 : 0 < p.t) (ha1 : p.a1 < 0)
    (hZ2 : 0 < p.Z2) (hZ1 : p.Z1 < 0)
    (hF82 : 0 < p.t * (1 - p.a1 - p.a3) + p.a2 * (p.s - 1)) (hF85 : 0 < p.s + p.t - 1)
    (hg1 : p.a2 ≤ p.t) (hg3 : 0 < p.f1) (hg5 : 0 < p.a1 + p.s * p.a3)
    (hg6 : 0 < p.t * (p.a1 + p.a3) + (1 - p.s) * (p.a2 - 1)) (hPK : 0 ≤ PK p)
    (hG : 0 ≤ p.rowG G) (hFD : 0 ≤ p.rowFD G) (hK : 0 ≤ p.rowK46 G) (hJ : 0 ≤ p.rowJ G)
    (hL : ipG G (vP6 - p.P2) (p.P3 - p.P2) ≤ 0) : False := by
  have ht1 : 1 < p.t := by nlinarith [I1 p, mul_pos ht0 hg3, mul_nonneg (sub_nonneg.2 hg1) hF85.le]
  have ha21 : 1 < p.a2 := by
    nlinarith [I2 p, mul_pos ht0 hg3, mul_pos (sub_pos.2 ht1) hg6]
  have h3 : 0 < p.a3 := by linarith
  have ht1' : 0 < p.t - 1 := by linarith
  have hmZ : 0 < -p.Z1 := by linarith
  have hf3 : 0 < p.f3 := by
    rw [I7]; have := sub_pos.2 ha21
    have : 0 < p.s * (p.a2 - 1) * p.Z2 := by positivity
    have : 0 < p.a2 * (p.t - 1) * (-p.Z1) := by positivity
    linarith
  have hD : 0 < p.D := by
    rw [I5]
    have : 0 < p.Z2 * (p.f1 + (p.t - 1) * (p.a1 + p.s * p.a3)) := by positivity
    have : 0 < (-p.Z1) * (p.t - 1) * (p.a2 + p.a3 * p.t) := by positivity
    linarith
  have hNG : 0 < p.NG := by
    rw [I6]
    have h1 : 0 < ((p.a3 - 1) * p.t + p.a2) * (p.Z2 * p.f1 + (-p.Z1) * p.a2 * (p.t - 1)) := by
      have := sub_pos.2 ha3; positivity
    have h2 : 0 ≤ p.Z2 * (p.t - 1) * ((-p.a1) * (p.t - p.a2) + p.a2 * p.a3 * p.s) := by
      have := sub_nonneg.2 hg1; have : 0 < -p.a1 := by linarith
      positivity
    linarith
  have hid := closeC p G hs
  have hpd : 0 < G 0 0 := by
    have := hPD (vv 1 0 0) (by
      intro h; have := congrFun h 0; simp [vv] at this)
    simpa [ipG, Fin.sum_univ_three, vv] using this
  have hw : p.P3 - p.P2 ≠ 0 := by
    intro h; have := congrFun h 2
    simp [P3, P2, vv] at this; linarith
  have hq := hPD _ hw
  have ha31 := sub_pos.2 ha3
  have hden : 0 < p.a3 * (p.t - 1) * p.Z2 * p.D := by positivity
  have e0 : 0 < (p.a3 - 1) * (p.t - 1) * p.Z2 * p.D * ipG G (p.P3 - p.P2) (p.P3 - p.P2) := by positivity
  have e1 : 0 ≤ p.NG * p.rowG G := by positivity
  have e2 : 0 ≤ p.a3 ^ 2 * (p.t - 1) ^ 2 * PK p * p.rowFD G := by positivity
  have e3 : 0 ≤ p.a3 * (p.t - 1) * p.f3 * PK p * p.rowK46 G := by positivity
  have e4 : 0 ≤ (p.t - p.a2) * p.Z2 * p.D * p.rowJ G := by
    have := sub_nonneg.2 hg1; positivity
  have e5 : 0 ≤ p.f1 * p.f3 * PK p * G 0 0 := by positivity
  have : p.a3 * (p.t - 1) * p.Z2 * p.D * ipG G (vP6 - p.P2) (p.P3 - p.P2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hden.le hL
  linarith

/-! ### Bridge to the tree -/

/-- **Collar i = 2, cell a3 > 1, on the tree** (Claim A2 sign facts derived; rows carried in frame Z). -/
theorem collar_i2_a3gt1_tree' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) < F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) < F.f 2 (x 6)) (hg6 : F.f 8 (x 5) < F.f 8 (x 2))
    (ha3 : F.f 3 (x 2) < F.f 3 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6))
    (hG : 0 ≤ (frameFz x s t).rowG (frameGram x 0 4 5 6))
    (hFD : 0 ≤ (frameFz x s t).rowFD (frameGram x 0 4 5 6))
    (hK : 0 ≤ (frameFz x s t).rowK46 (frameGram x 0 4 5 6))
    (hJ : 0 ≤ (frameFz x s t).rowJ (frameGram x 0 4 5 6))
    (hL : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 2 0) ≤ 0) : False := by
  have hE := frameE_0456_ne F hx3
  have hEY := frameE_det_ne_Y F
  have hY3 := frameY_x3 hE hx3
  have hY4 := frameY_p x 0 4 5 6 hE
  have hY5 := frameY_q x 0 4 5 6 hE
  have hY6 := frameY_r x 0 4 5 6 hE
  have hY0 := frameY_v x 0 4 5 6
  have hY3a : frameY x 0 4 5 6 3 0 = s := by rw [hY3]; rfl
  have hY3b : frameY x 0 4 5 6 3 1 = t := by rw [hY3]; rfl
  have hY3c : frameY x 0 4 5 6 3 2 = 0 := by rw [hY3]; rfl
  -- facet 3: a3 > 1
  have l3 := f_lin F 0 4 5 6 hE 3 2
  rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide), F.zero 3 5 (by decide)] at l3
  have h3x6 := F.neg 3 6 (by decide)
  have ha31 : 1 < frameY x 0 4 5 6 2 2 := by
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hh) h3x6.le]
  have ha3p : 0 < frameY x 0 4 5 6 2 2 := by linarith
  -- facet 4
  have l4 := f_lin F 0 4 5 6 hE 4 2
  have l4b := f_lin F 0 4 5 6 hE 4 3
  have l4c := f_lin F 0 4 5 6 hE 4 1
  rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at l4 l4b l4c
  rw [hY3a, hY3b, hY3c] at l4b
  have hd5 := F.neg 4 5 (by decide)
  have h42 := F.neg 4 2 (by decide)
  have h41 := F.neg 4 1 (by decide)
  obtain ⟨ha2, hb2, hgg1⟩ := facet_g1' (F.f 4 (x 5)) (frameY x 0 4 5 6 2 1) (frameY x 0 4 5 6 1 1) t hd5
    (by rw [l4] at h42; linarith) (by rw [l4c] at h41; linarith)
    (by rw [l4b, l4] at hg1; linarith)
  -- facet 2
  have l2 := f_lin F 0 4 5 6 hE 2 2
  have l2b := f_lin F 0 4 5 6 hE 2 3
  rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at l2
  rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at l2b
  rw [hY3a, hY3b, hY3c] at l2b
  have he4 := F.neg 2 4 (by decide)
  have he6 := F.neg 2 6 (by decide)
  obtain ⟨ha1, hgg5⟩ := facet_g5 (F.f 2 (x 4)) (F.f 2 (x 6)) (frameY x 0 4 5 6 2 0)
    (frameY x 0 4 5 6 2 2) s he4 he6 ha3p (by linarith) (by rw [l2b] at hg5; linarith)
  -- facet 8
  have l8 := f_lin F 0 4 5 6 hE 8 2
  have l8b := f_lin F 0 4 5 6 hE 8 3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at l8 l8b
  rw [F.zero 8 3 (by decide)] at l8b
  rw [hY3a, hY3b, hY3c] at l8b
  have hc0 := F.neg 8 0 (by decide)
  have hc5 := F.neg 8 5 (by decide)
  have h82 := F.neg 8 2 (by decide)
  obtain ⟨hF85, hF82, hmg6⟩ := facet_g8 (F.f 8 (x 0)) (F.f 8 (x 5)) (F.f 8 (x 2)) s t
    (frameY x 0 4 5 6 2 0) (frameY x 0 4 5 6 2 1) (frameY x 0 4 5 6 2 2) ht hc0 hc5
    (by linarith) (by rw [l8]; ring) h82 hg6
  -- facet 6
  have l6 := f_lin F 0 4 5 6 hE 6 2
  have l6b := f_lin F 0 4 5 6 hE 6 3
  rw [F.zero 6 2 (by decide), F.zero 6 5 (by decide)] at l6
  rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at l6b
  rw [hY3a, hY3b, hY3c] at l6b
  have h60 := F.neg 6 0 (by decide)
  have hgg3 := facet_g3 s t (frameY x 0 4 5 6 2 0) (frameY x 0 4 5 6 2 1) (frameY x 0 4 5 6 2 2)
    (F.f 6 (x 0)) (F.f 6 (x 4)) (F.f 6 (x 6)) hs ha3p h60 (by linarith) (by linarith) hg3
  -- facets 0 and 1
  have l0a := f_lin F 0 4 5 6 hE 0 2
  have l0b := f_lin F 0 4 5 6 hE 0 1
  rw [F.zero 0 2 (by decide), F.zero 0 0 (by decide)] at l0a
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide)] at l0b
  have l1a := f_lin F 0 4 5 6 hE 1 2
  have l1b := f_lin F 0 4 5 6 hE 1 1
  rw [F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at l1a l1b
  rw [F.zero 1 1 (by decide)] at l1b
  have h04 := F.neg 0 4 (by decide)
  have h05 := F.neg 0 5 (by decide)
  have h06 := F.neg 0 6 (by decide)
  have h14 := F.neg 1 4 (by decide)
  have h12 := F.neg 1 2 (by decide)
  obtain ⟨hZ2, hmZ1⟩ := facet_Z (frameY x 0 4 5 6 2 0) (frameY x 0 4 5 6 2 1) (frameY x 0 4 5 6 2 2)
    (frameY x 0 4 5 6 1 0) (frameY x 0 4 5 6 1 1) (frameY x 0 4 5 6 1 2)
    (F.f 0 (x 4)) (F.f 0 (x 5)) (F.f 0 (x 6)) (F.f 1 (x 4)) (F.f 1 (x 5)) h04 h05 h06
    (by linarith) (by linarith) h14 (by linarith) (by rw [l1a] at h12; linarith) hb2
  -- PhiA
  have hPK := phiA_pk hE hEY hx3 hPhiA
  -- class row
  have hsy : ∀ a b, frameGram x 1 0 2 6 a b = frameGram x 1 0 2 6 b a := frameGram_symm x 1 0 2 6
  have eL : rowL1_note x 1 0 2 6 2 0 =
      symOuter (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2) := rfl
  rw [eL, pairG_symOuter_eq _ hsy, ← inner_g x 1 0 2 6 hEY 6 2 3 2, inner_g x 0 4 5 6 hE 6 2 3 2] at hL
  have hv2 : frameY x 0 4 5 6 2 = (frameFz x s t).P2 := by
    ext i; fin_cases i <;> rfl
  have hv3 : frameY x 0 4 5 6 3 = (frameFz x s t).P3 := by
    rw [hY3]; ext i; fin_cases i <;> rfl
  have hv6 : frameY x 0 4 5 6 6 = vP6 := by
    rw [hY6]; ext i; fin_cases i <;> rfl
  rw [hv2, hv3, hv6] at hL
  exact collar_i2_a3gt1_core' (frameFz x s t) (frameGram x 0 4 5 6) (frameGram_symm x 0 4 5 6)
    (fun w hw => frameGram_quad x 0 4 5 6 hE w hw) ha31 hs ht ha1 hZ2 (by
      show frameY x 0 4 5 6 2 0 * frameY x 0 4 5 6 1 2 - frameY x 0 4 5 6 2 2 * frameY x 0 4 5 6 1 0 < 0
      linarith)
    hF82 hF85 hgg1 hgg3 hgg5 hmg6 hPK hG hFD hK hJ hL

/-- **Collar i = 2, cell a3 > 1, on the tree, with the pivot rows G, FD, K46, J of the F(s) list**
(`pairG G (pivC rho sigma) <= 0` is `rho^T G sigma >= 0`, frame `Y = frameY x 1 0 2 6`). -/
theorem collar_i2_a3gt1_piv' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) < F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) < F.f 2 (x 6)) (hg6 : F.f 8 (x 5) < F.f 8 (x 2))
    (ha3 : F.f 3 (x 2) < F.f 3 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6))
    (hG : pairG (frameGram x 1 0 2 6)
      (pivC (rhoG (frameY x 1 0 2 6)) (sigG (frameY x 1 0 2 6))) ≤ 0)
    (hFD : pairG (frameGram x 1 0 2 6)
      (pivC (rhoFD (frameY x 1 0 2 6)) (sigFD (frameY x 1 0 2 6))) ≤ 0)
    (hK : pairG (frameGram x 1 0 2 6)
      (pivC (rhoK (frameY x 1 0 2 6)) (sigK (frameY x 1 0 2 6))) ≤ 0)
    (hJ : pairG (frameGram x 1 0 2 6)
      (pivC (rhoJ (frameY x 1 0 2 6)) (sigJ (frameY x 1 0 2 6))) ≤ 0)
    (hL : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 2 0) ≤ 0) : False := by
  have hEY := frameE_det_ne_Y F
  have hEZ := frameE_0456_ne F hx3
  obtain ⟨ha31, hF82⟩ := piv_facts F ht hx3 hg6 ha3
  have hsy : ∀ a b, frameGram x 1 0 2 6 a b = frameGram x 1 0 2 6 b a := frameGram_symm x 1 0 2 6
  have hsz : ∀ a b, frameGram x 0 4 5 6 a b = frameGram x 0 4 5 6 b a := frameGram_symm x 0 4 5 6
  have hZ := frameY_Z hEZ hx3
  rw [pairG_pivC_eq _ hsy] at hG hFD hK hJ
  have a3p : 0 < (frameFz x s t).a3 := by show 0 < frameY x 0 4 5 6 2 2; linarith
  refine collar_i2_a3gt1_tree' F hs ht hx3 hg1 hg3 hg5 hg6 ha3 hPhiA ?_ ?_ ?_ ?_ hL
  · refine row_nonneg x hEY hEZ rhoG sigG (compat_rhoG x) (compat_sigG x) (frameFz x s t).s _ hs
      ?_ (by linarith)
    rw [hZ]; exact zG_factor _ _ hsz
  · refine row_nonneg x hEY hEZ rhoFD sigFD (compat_rhoFD x) (compat_sigFD x)
      ((frameFz x s t).a3 * (frameFz x s t).t) _ (mul_pos a3p ht) ?_ (by linarith)
    rw [hZ]; exact zFD_factor _ _ hsz
  · refine row_nonneg x hEY hEZ rhoK sigK (compat_rhoK x) (compat_sigK x) _ _ hF82 ?_ (by linarith)
    rw [hZ]; exact zK_factor _ _ hsz
  · refine row_nonneg x hEY hEZ rhoJ sigJ (compat_rhoJ x) (compat_sigJ x)
      ((frameFz x s t).a3 * (frameFz x s t).s ^ 2) _ (mul_pos a3p (pow_pos hs 2)) ?_ (by linarith)
    rw [hZ]; exact zJ_factor _ _ hsz
/-- The collar premises (all metric-free). -/
structure CollarPre' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  hC : CbarIn x
  hs : 0 < s
  ht : 0 < t
  hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)
  hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)
  hg3 : F.f 6 (x 6) < F.f 6 (x 4)
  hg5 : F.f 2 (x 3) < F.f 2 (x 6)
  hg6 : F.f 8 (x 5) < F.f 8 (x 2)
  hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)
  hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6)

/-- Validity of the FA pivot `(rhoFA, sigFA)` on cycle `0 5 3 6`. -/
def CollarValidFA' (x : Fin 7 → ℝ³) : Prop :=
  ∀ (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CollarPre' F s t →
    ∃ q s0, PivValid (frameY x 1 0 2 6) cycFA (rhoFA (frameY x 1 0 2 6))
      (sigFA (frameY x 1 0 2 6)) q s0
/-- Validity of the FD pivot `(rhoFD, sigFD)` on cycle `0 2 3 4`. -/
def CollarValidFD' (x : Fin 7 → ℝ³) : Prop :=
  ∀ (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CollarPre' F s t →
    ∃ q s0, PivValid (frameY x 1 0 2 6) cycFD (rhoFD (frameY x 1 0 2 6))
      (sigFD (frameY x 1 0 2 6)) q s0
/-- Validity of the G pivot `(rhoG, sigG)` on cycle `0 5 3 6`. -/
def CollarValidG' (x : Fin 7 → ℝ³) : Prop :=
  ∀ (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CollarPre' F s t →
    ∃ q s0, PivValid (frameY x 1 0 2 6) cycFA (rhoG (frameY x 1 0 2 6))
      (sigG (frameY x 1 0 2 6)) q s0
/-- Validity of the K46 pivot `(rhoK, sigK)` on cycle `c04625`. -/
def CollarValidK' (x : Fin 7 → ℝ³) : Prop :=
  ∀ (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CollarPre' F s t →
    ∃ q s0, PivValid (frameY x 1 0 2 6) c04625 (rhoK (frameY x 1 0 2 6))
      (sigK (frameY x 1 0 2 6)) q s0
/-- Validity of the J pivot `(rhoJ, sigJ)` on cycle `0 1 2 3 5`, only on `a3 > 1`. -/
def CollarValidJ' (x : Fin 7 → ℝ³) : Prop :=
  ∀ (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CollarPre' F s t → F.f 3 (x 2) < F.f 3 (x 6) →
    ∃ q s0, PivValid (frameY x 1 0 2 6) cycJ (rhoJ (frameY x 1 0 2 6))
      (sigJ (frameY x 1 0 2 6)) q s0

/-- The open cell: class `i = 2` (L1 note row 2 is the first failure) with `a3 <= 1`, with the
residue premises of `hL2_res`. -/
def CollarOpenI2Low' (x : Fin 7 → ℝ³) : Prop :=
  ∀ (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CollarPre' F s t →
    (∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0) →
    ¬ F.f 3 (x 2) < F.f 3 (x 6) →
    (∀ o : Fin 4, o < 2 → LexPosL fun l : Fin 2 =>
      pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 o l)) →
    pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 2 0) ≤ 0 →
    (∀ j : Fin 4, 0 ≤ pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 j 0)) →
    ¬ (F.f 8 (x 2) < F.f 8 (x 0) ∧
        ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
          pairG (frameGram x 1 0 2 6) (rowsV1_lex x 1 0 2 6 o l)) →
    ¬ (F.f 4 (x 3) < F.f 4 (x 2) ∧
        ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
          pairG (frameGram x 1 0 2 6) (rowsV2_lex x 1 0 2 6 o l)) →
    IsRupert (univ.image x)

private theorem level0_nonpos' {r : Fin 2 → ℝ} (h : ¬ LexPosL r) : r 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  exact h ⟨0, fun l' hl' => absurd hl' (by simp), hlt⟩

private theorem level0_nonneg' {r : Fin 2 → ℝ} (h : LexPosL r) : 0 ≤ r 0 := by
  obtain ⟨l, hl0, hlpos⟩ := h
  fin_cases l
  · exact hlpos.le
  · exact (hl0 0 (by decide)).ge

private theorem ff4 {P : Fin 4 → Prop} (h : ∃ i : Fin 4, ¬ P i) :
    ∃ i : Fin 4, (∀ o : Fin 4, o < i → P o) ∧ ¬ P i := by
  by_cases h0 : P 0
  · by_cases h1 : P 1
    · by_cases h2 : P 2
      · by_cases h3 : P 3
        · obtain ⟨i, hi⟩ := h
          fin_cases i <;> contradiction
        · refine ⟨3, fun o ho => ?_, h3⟩
          fin_cases o <;> first | exact h0 | exact h1 | exact h2 | exact absurd ho (by decide)
      · refine ⟨2, fun o ho => ?_, h2⟩
        fin_cases o <;> first | exact h0 | exact h1 | exact absurd ho (by decide)
    · refine ⟨1, fun o ho => ?_, h1⟩
      fin_cases o <;> first | exact h0 | exact absurd ho (by decide)
  · exact ⟨0, fun o ho => absurd ho (by simp), h0⟩

/-! ### The wiring theorem -/

theorem collar_L2res_of_cells' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1s : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hg3s : F.f 6 (x 6) < F.f 6 (x 4))
    (hg5s : F.f 2 (x 3) < F.f 2 (x 6))
    (hg6neg : F.f 8 (x 5) < F.f 8 (x 2))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hvFA : CollarValidFA' x) (hvFD : CollarValidFD' x) (hvG : CollarValidG' x)
    (hvK : CollarValidK' x) (hvJ : CollarValidJ' x) (hOpen : CollarOpenI2Low' x) :
    F.f 8 (x 5) < F.f 8 (x 2) →
      (¬ ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
        pairG (frameGram x 1 0 2 6) (rowsL1_lex x 1 0 2 6 o l)) →
      (∀ o : Fin 4, LexPosL fun l : Fin 2 =>
        pairG (frameGram x 1 0 2 6) (rowsL2_lex x 1 0 2 6 o l)) →
      ¬ (F.f 8 (x 2) < F.f 8 (x 0) ∧
          ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
            pairG (frameGram x 1 0 2 6) (rowsV1_lex x 1 0 2 6 o l)) →
      ¬ (F.f 4 (x 3) < F.f 4 (x 2) ∧
          ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
            pairG (frameGram x 1 0 2 6) (rowsV2_lex x 1 0 2 6 o l)) →
      IsRupert (univ.image x) := by
  intro _ h1 h2 hV1 hV2
  have hpre : CollarPre' F s t := ⟨hC, hs, ht, hx3, hg1s, hg3s, hg5s, hg6neg, hPhiA, hPhiB⟩
  have hE := frameE_det_ne_of_fac F
  have hex1 : ∃ i : Fin 4, ¬ LexPosL fun l : Fin 2 =>
      pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 i l) := by
    push Not at h1
    obtain ⟨o, ho⟩ := h1
    fin_cases o
    · exact ⟨0, ho⟩
    · exact ⟨2, ho⟩
    · exact ⟨1, ho⟩
    · exact ⟨3, ho⟩
  obtain ⟨i, hhold1, hfail1⟩ := ff4 hex1
  have hL2 : ∀ j : Fin 4, 0 ≤ pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 j 0) :=
    fun j => level0_nonneg' (h2 (![0, 1, 3, 2] j))
  have hlev := level0_nonpos' hfail1
  fin_cases i
  · exact Minimality.T24.TailCollarA0.tailA0_core_collar F hC hs ht hx3 hg1s hg3s.le hg5s.le
      hPhiA hPhiB hE hGo hlev
  · rcases rowOr F (k := 4) (by norm_num) cycFA cycFA_inj (hvFA F s t hpre) with hFA | hR
    · rcases rowOr F (k := 4) (by norm_num) cycFD cycFD_inj (hvFD F s t hpre) with hFD | hR
      · exact absurd (collar_i1_empty_C F hC hs ht hx3 hg1s hg3s hg5s hg6neg hFA hFD hlev
          (hL2 1) (hL2 2)) id
      · exact hR
    · exact hR
  · by_cases ha3 : F.f 3 (x 2) < F.f 3 (x 6)
    · rcases rowOr F (k := 4) (by norm_num) cycFA cycFA_inj (hvG F s t hpre) with hG | hR
      · rcases rowOr F (k := 4) (by norm_num) cycFD cycFD_inj (hvFD F s t hpre) with hFD | hR
        · rcases rowOr F (k := 5) (by norm_num) c04625 c04625_inj (hvK F s t hpre) with hK | hR
          · rcases rowOr F (k := 5) (by norm_num) cycJ cycJ_inj (hvJ F s t hpre ha3) with hJ | hR
            · exact (collar_i2_a3gt1_piv' F hs ht hx3 hg1s hg3s hg5s hg6neg ha3 hPhiA hG hFD hK hJ
                hlev).elim
            · exact hR
          · exact hR
        · exact hR
      · exact hR
    · exact hOpen F s t hpre hGo ha3 hhold1 hlev hL2 hV1 hV2
  · exact tail3_noL2 F hC hs ht hx3 hg1s hg3s.le hg5s.le hPhiA hPhiB hGo hhold1 hlev

/-- **Collar cover, final form:** `collar_cover` with `hK`, `hLa`, `h12_res`, `hL2_res`
discharged; carried: the five validity Props and the open cell `hOpen`. -/
theorem collar_cover_final' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1s : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hg3s : F.f 6 (x 6) < F.f 6 (x 4))
    (hg5s : F.f 2 (x 3) < F.f 2 (x 6))
    (hg6neg : F.f 8 (x 5) < F.f 8 (x 2))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hvFA : CollarValidFA' x) (hvFD : CollarValidFD' x) (hvG : CollarValidG' x)
    (hvK : CollarValidK' x) (hvJ : CollarValidJ' x) (hOpen : CollarOpenI2Low' x) :
    IsRupert (univ.image x) :=
  Minimality.T24.TailCollarCover.collar_cover F hC hs ht hx3 hg1s hg3s hg5s hg6neg hGo
    hPhiA hPhiB
    (Minimality.T24.TailCollarA0.hK_of_TH F hC ht hx3 hg1s)
    (Minimality.T24.TailCollarA0.hLa_of_TH F hC ht hx3 hg1s hPhiA)
    (collar_L2res_of_cells' F hC hs ht hx3 hg1s hg3s hg5s hg6neg hGo hPhiA hPhiB hvFA hvFD hvG hvK
      hvJ hOpen)
    (Minimality.T24.Tail12Fac.tailCert_12_of_fac F hC)

end Minimality.T24.CollarWireG1
