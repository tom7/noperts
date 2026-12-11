module

public import Minimality.TailK1cClose
public import Minimality.Type24TieSigma

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailK1cClose2

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.TailK1Facts Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close Minimality.TailK2Close2 Minimality.TailSplit
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly Minimality.TailK2Wire
  Minimality.SeamRoute2 Minimality.MidG0SeamS Minimality.EdgeTieBridge Minimality.EdgeViewLink
  Minimality.SeamGeView32 Minimality.EdgeTieBridge.SeamInst Minimality.RowC01234N
  Minimality.TailK1cClose

/-! ### Part 1: `s < 1` from `D0 > 0` -/

/-- **`s < 1` on K1c.**  `D0 = kW a' - lam (1-r) d4`, `a' = (1-s) lam - d4`. -/
theorem K1c_s_lt_one {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t)
    (hD0 : 0 < D0f P3 P4 P5 s t) (hkW : 0 < kWf P3 P4) (hlam : 0 < lamf P3 P4)
    (hr1 : P3 2 < 1) (hd4 : 0 < d4f P3 P4) : s < 1 := by
  rw [D0_a' hx] at hD0
  have h1 : 0 < kWf P3 P4 * ((1 - s) * lamf P3 P4 - d4f P3 P4) := by
    nlinarith [mul_pos (mul_pos hlam (sub_pos.2 hr1)) hd4]
  have h2 : 0 < (1 - s) * lamf P3 P4 - d4f P3 P4 := pos_of_mul_pos_right h1 hkW.le
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg (sub_nonneg.2 hn) hlam.le]

/-! ### Part 2: `l3 > 0` -/

/-- Pure real core of `l3 > 0`: `hna` is the consequence `d > 1 -> a <= 1` of `not Q45HalfPred`
(with `s < 1`).  `s < 1` is not used here, only through `hna`. -/
theorem l3_core (a c f d p r s t : ℝ) (hc : 0 < c) (hf : 0 < f) (ht : 0 < t) (hpa : p < a)
    (hrc : r < c) (hr : r = s * c + t * f) (hp : p = 1 + s * (a - 1) + t * (d - 1))
    (hna : 1 < d → a ≤ 1) : 0 < r * (a - 1) + c * (1 - p) := by
  rcases le_or_gt a 1 with ha | ha
  · nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_pos.2 hrc).le, mul_pos hc (sub_pos.2 hpa)]
  · have hd : d ≤ 1 := by
      by_contra h; push Not at h; exact absurd (hna h) (not_le.2 ha)
    have e : r * (a - 1) + c * (1 - p) = t * (f * (a - 1) + c * (1 - d)) := by
      rw [hr, hp]; ring
    rw [e]
    exact mul_pos ht (by nlinarith [mul_pos hf (sub_pos.2 ha), mul_nonneg hc.le (sub_nonneg.2 hd)])

theorem det3_comb_b (a b c : ℝ³) (p q : ℝ) : det3 (p • a + q • b) b c = p * det3 a b c := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring

theorem D6_ne {x : Fin 7 → ℝ³} {s t : ℝ} (hE : (frameE x 1 0 2 6).det ≠ 0) (H : Facts (Yf x) s t) :
    det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := by
  have e := Minimality.SeamRoute2.det3_frame (x := x) (Yf x) (frame_decomp209 hE) 4 0 5 0 6 0
  have ha := H.a6
  rw [e]
  refine mul_ne_zero (Delta_ne60 hE) ?_
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6] at ha
  simp only [H.hY0, H.hY6, Pi.sub_apply] 
  simp at ha ⊢
  intro h; nlinarith [ha]

theorem dec_unique {x : Fin 7 → ℝ³} {s t s' t' : ℝ} (hE : (frameE x 1 0 2 6).det ≠ 0)
    (H : Facts (Yf x) s t)
    (h : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h' : x 3 - x 0 = s' • (x 4 - x 0) + t' • (x 5 - x 0)) : s' = s := by
  have hD := D6_ne hE H
  have e1 := congrArg (fun w => det3 w (x 5 - x 0) (x 6 - x 0)) h
  have e2 := congrArg (fun w => det3 w (x 5 - x 0) (x 6 - x 0)) h'
  simp only [det3_comb_b] at e1 e2
  have : (s' - s) * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · exact absurd h0 hD

theorem n5_coord {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (v : Fin 7) : ⟪F.N 5, x v - x 0⟫ = (Yf x v 0 - 1) * F.f 5 (x 0) := by
  have e := Minimality.T24.M4.fac_eval F 5 v
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  have h := frameY_eq_obl hE v
  have h0 : Yf x v 0 = oblX0 x v := by simp [h]
  rw [← F.hN 5 (x v) (x 0), e, h0]; ring

theorem a_le_one_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hE : (frameE x 1 0 2 6).det ≠ 0) (H : Facts (Yf x) s t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1)
    (hQ : ¬ Q45HalfPred F) (hd : 1 < Yf x 5 0) : Yf x 4 0 ≤ 1 := by
  have hf0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have hA1 : ∀ s' t' : ℝ, 0 < s' → 0 < t' → 1 < s' + t' →
      x 3 - x 0 = s' • (x 4 - x 0) + t' • (x 5 - x 0) → s' ≤ 1 := by
    intro s' t' _ _ _ hdec
    have := dec_unique hE H hx3 hdec
    linarith
  have h5 : ⟪F.N 5, x 5 - x 0⟫ < 0 := by
    rw [n5_coord F hE]; nlinarith
  have h4 := Minimality.T24.Q24.a4_le_of_not_half F hA1 h5 hQ
  rw [n5_coord F hE] at h4
  by_contra hn; push Not at hn
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hn) hf0]

/-- `l3 > 0` on K1c: `p < a`, `A < 0`, `s < 1`, `not Q45HalfPred`. -/
theorem l3_pos {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hE : (frameE x 1 0 2 6).det ≠ 0) (H : Facts (Yf x) s t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1)
    (hQ : ¬ Q45HalfPred F) (hpa : Yf x 3 0 < Yf x 4 0) (hrc : Yf x 3 2 < Yf x 4 2) :
    0 < l3f (Yf x 3) (Yf x 4) := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords (facts_hxx H)
  unfold l3f
  exact l3_core (Yf x 4 0) (Yf x 4 2) (Yf x 5 2) (Yf x 5 0) (Yf x 3 0) (Yf x 3 2) s t H.p42 H.p52 H.ht hpa hrc hr hp
    (a_le_one_of hE H hx3 hs1 hQ)

/-! ### Part 3: closer without `hl3` -/

structure K1cLits' (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) : Prop where
  hA : Y 3 2 * Y 4 0 - Y 3 0 * Y 4 2 < 0
  hpa : Y 3 0 < Y 4 0
  hD0 : 0 < D0f (Y 3) (Y 4) (Y 5) s t
  hLamD : 0 ≤ LamD Y
  hLam2 : 0 < Lam2_244 Y
  h1 : 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * Y 3 0
  h2 : 0 < (Y 4 2 - 1) * Y 3 0 + dD Y 4
  h3 : 0 < (Y 4 2 - 1) * dD Y 5 + dD Y 4 * (1 - Y 5 2)
  h4 : 0 < Y 4 2 * (dD Y 0 - dD Y 5) - Y 5 2 * (dD Y 0 - dD Y 4)
  hQq : 0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
    t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2))

/-- **K1c closer, `hl3` derived.**  `hQ` = `not Q45HalfPred F` (named; to be supplied from the tail
context).  `hY1`, `hY2` (cell boundaries) are still hypotheses. -/
theorem isRupert_tailK1c' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F) (L : K1cLits' (Yf x) s t)
    (hQ : ¬ Q45HalfPred F)
    (hY1 : Yf x 4 1 * (1 - Yf x 3 2) - Yf x 3 1 * (1 - Yf x 4 2) ≠ 0)
    (hY2 : (1 - Yf x 4 0) * (1 - Yf x 3 2) - Yf x 4 2 * Yf x 3 0 ≠ 0)
    (hf2 : 0 < ⟪F.N 2, x 3 - x 6⟫) : IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := C.facts
  have hr1 := r_lt_one_of_classC hC
  have hd4 := facts_d4x H
  have hd0 := facts_d0x H
  have hb2 := facts_b2x H
  have hgdet : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det < 0 := C.hg
  have hg : gf (Yf x 3) (Yf x 4) < 0 := by
    have h := hgdet
    rw [det_eq_dt, H.hY0, H.hY2, H.hY6] at h
    exact h
  have hkW : 0 < kWf (Yf x 3) (Yf x 4) := by
    rw [kW_eq]; nlinarith [mul_pos H.p32 (neg_pos.2 hb2)]
  have hLamDf : 0 ≤ LamDf (Yf x 3) (Yf x 4) (Yf x 5) := by
    have h := L.hLamD
    unfold LamD aD at h
    rw [det_eq_dt, det_eq_dt, H.hY0, H.hY2, H.hY6] at h
    exact h
  obtain ⟨_, hlam⟩ := lam_pos (facts_hxx H) hd0 hd4 H.p41 H.p31 H.ht hLamDf
  have hs1 : s < 1 := K1c_s_lt_one (facts_hxx H) L.hD0 hkW hlam hr1 hd4
  have hrc : Yf x 3 2 < Yf x 4 2 := by
    by_contra hn; push Not at hn
    nlinarith [mul_pos H.p42 (sub_pos.2 L.hpa), mul_nonneg H.p40.le (sub_nonneg.2 hn),
      L.hA]
  have hl3 := l3_pos hE H C.hx3 hs1 hQ L.hpa hrc
  exact isRupert_tailK1c C hC
    ⟨L.hA, L.hpa, L.hD0, L.hLamD, hl3, hY1, hY2, L.hLam2, L.h1, L.h2, L.h3, L.h4, L.hQq⟩ hf2

/-! ### Satisfiability: the exact K1c witness `YS461` of `TailK1cClose` -/

theorem K1cLits'_YS : K1cLits' YS461 (4077/25000) (1542/625) := by
  have h := K1cLits_YS
  exact ⟨h.hA, h.hpa, h.hD0, h.hLamD, h.hLam2, h.h1, h.h2, h.h3, h.h4, h.hQq⟩

theorem YS461_ne :
    YS461 4 1 * (1 - YS461 3 2) - YS461 3 1 * (1 - YS461 4 2) ≠ 0 ∧
    (1 - YS461 4 0) * (1 - YS461 3 2) - YS461 4 2 * YS461 3 0 ≠ 0 :=
  ⟨K1cLits_YS.hY1, K1cLits_YS.hY2⟩

/-- the real-level `l3`, `s < 1` facts hold at the witness: `s = 4077/25000 < 1`, `l3 > 0`. -/
theorem YS461_l3 : 0 < l3f (YS461 3) (YS461 4) ∧ (4077/25000 : ℝ) < 1 :=
  ⟨K1cLits_YS.hl3, by norm_num⟩

end Minimality.TailK1cClose2
