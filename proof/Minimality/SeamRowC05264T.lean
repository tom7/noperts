module

public import Minimality.SeamRowC05264S
public import Minimality.TailFlipFacet

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-!
# S225 on the true seam domain (`SeamRowC05264T`)

Derives the cell literals of `SeamRowC05264S.s225_of_seam` on the true `CoreRestDomain` seam
(`Facts Y s t`, `g = 0`, `1 < d`, `1 < q`, `not S2`, `¬ Q45HalfHyp F s t`, `¬ FacetCellF F`):
- `p_le_d_of_not_q45` and `a_le_one_of_not_q45`: `Y 3 0 ≤ Y 5 0` and `Y 4 0 ≤ 1` from `d > 1`, `not S2`,
  and `¬ Q45HalfHyp F s t`.
- `hE50v1_of_seam`, `hE50v6_of_seam`, `hE46v3_of_seam`: derived from `Facts Y s t` and `p ≤ d` alone.
- `facetCellF_of_seam_t_le_one`: for `t ≤ 1` with `t < 1 ∨ 0 < K`, `u = (x 5 - x 2) + ε • (x 1 - x 2)`
  gives `FacetCellF F` at facet `3` (`G = 0345`).
- `hE46v1_of_seam`: derived unconditionally from `¬ FacetCellF F` (since `E46v1 ≤ 0` forces `t < 1`).
- `htdp_of_seam`, `hE04v6_of_seam`: derived under `t ≠ 1 ∨ K ≠ 0`.
- `hE04v1_of_dp`: derived unconditionally once `hdp : Y 3 0 < Y 5 0` holds.
- `s225_of_true_seam`: corollary of `SeamRowC05264S.s225_of_seam` retaining only `hdp`, `htK : t ≠ 1 ∨ K ≠ 0`,
  and the three conv literals (`hS1`, `hM0`, `hM1`).
- `obstruction_pd`: exact rational point (`s = 1, t = 2`, `Y 4 = (1/2, 1/2, 5/4)`,
  `Y 5 = (3/2, 3/2, 1/2)`, `Y 3 = (3/2, 7/2, 9/4)`) satisfying `SeamShape` and `¬ Q45HalfHyp`
  (and `¬ FacetCellF` verified by C++ facet sweep) with `Y 3 0 = Y 5 0`.
-/

namespace Minimality.SeamRowC05264T

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Z0 Minimality.T24.ResidueRows Minimality.T24.TailCerts Minimality.T24.Q45
  Minimality.T24.M4 Minimality.TailRowsE Minimality.Frame Minimality.TailFlipFacet
  Minimality.SeamRowC05264 Minimality.SeamRowC05264S

/-- `K` in frame `Y` coordinates: `det3 (Y 5 - Y 6) (Y 2 - Y 6) (Y 4 - Y 6)`. -/
def KY (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![Y 5 - Y 6, Y 2 - Y 6, Y 4 - Y 6]).det

lemma frame_K_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (H : Facts (frameY x 1 0 2 6) s t) :
    det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) =
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * KY (frameY x 1 0 2 6) := by
  have hE := frameE_det_ne_of_fac F
  have hx : ∀ i : Fin 7, x i - x 1 =
      frameY x 1 0 2 6 i 0 • (x 0 - x 1) + frameY x 1 0 2 6 i 1 • (x 2 - x 1) +
      frameY x 1 0 2 6 i 2 • (x 6 - x 1) := by
    intro i
    have hv := frame_eq (x := x) 1 0 2 6 hE i
    have hsub : x i - x 1 = emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) :=
      sub_eq_iff_eq_add'.mpr hv
    rw [hsub]
    ext k
    simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hdiff (i j : Fin 7) : x i - x j =
      (frameY x 1 0 2 6 i 0 - frameY x 1 0 2 6 j 0) • (x 0 - x 1) +
      (frameY x 1 0 2 6 i 1 - frameY x 1 0 2 6 j 1) • (x 2 - x 1) +
      (frameY x 1 0 2 6 i 2 - frameY x 1 0 2 6 j 2) • (x 6 - x 1) := by
    ext k
    have hi := congrArg (fun v : ℝ³ => v.ofLp k) (hx i)
    have hj := congrArg (fun v : ℝ³ => v.ofLp k) (hx j)
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hi hj ⊢
    linarith
  have h1 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
    have := Minimality.T24.M4.det3_frame x 1 0 0 0 1 0 0 0 1
    simpa using this
  rw [hdiff 5 6, hdiff 2 6, hdiff 4 6, Minimality.T24.M4.det3_frame, h1]
  simp only [KY, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
  ring

lemma N5_dot_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (H : Facts (frameY x 1 0 2 6) s t) (i j : Fin 7) :
    ⟪F.N 5, x i - x j⟫ =
      (frameY x 1 0 2 6 i 0 - frameY x 1 0 2 6 j 0) * F.f 5 (x 0) := by
  let Y := frameY x 1 0 2 6
  let dx := Y i 0 - Y j 0
  let dy := Y i 1 - Y j 1
  let dz := Y i 2 - Y j 2
  let c : Fin 7 → ℝ := fun k =>
    (if k = i then 1 else 0) - (if k = j then 1 else 0) -
    (if k = 0 then dx else 0) - (if k = 2 then dy else 0) - (if k = 6 then dz else 0) +
    (if k = 1 then dx + dy + dz else 0)
  have hc : ∑ k, c k • frameY x 1 0 2 6 k = 0 := by
    ext m
    fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp [c, dx, dy, dz, Y, Fin.sum_univ_seven, H.hY0, H.hY1, H.hY2, H.hY6] <;> ring
  have h := rel_f F c hc 5
  simp only [c, add_sub_assoc, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h
  rw [F.inner_sub]
  dsimp [dx] at h
  linarith

/-- `¬ Q45HalfHyp F s t` + `1 < d` + `not S2` forces `0 ≤ KY`, `Y 4 0 ≤ 1`, and
`0 < KY ∨ t ≤ 1 → Y 3 0 ≤ Y 5 0`. -/
theorem q45_conseq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd1 : 1 < frameY x 1 0 2 6 5 0)
    (hnotS2 : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧
                 frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
                 frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
                 (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨
                  frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hnotQ : ¬ Q45HalfHyp F s t) :
    0 ≤ KY (frameY x 1 0 2 6) ∧
    frameY x 1 0 2 6 4 0 ≤ 1 ∧
    (0 < KY (frameY x 1 0 2 6) ∨ t ≤ 1 → frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 5 0) := by
  obtain ⟨Y, hY_eq⟩ : ∃ Y, Y = frameY x 1 0 2 6 := ⟨_, rfl⟩
  have H : Facts Y s t := hY_eq ▸ facts_of_fac F hs ht hx3
  have e := e3 H
  rw [← hY_eq] at hd1 hnotS2 ⊢
  have h50 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have hdet_sq : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) *
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    have h := (type24OfFac F).det_ne
    have h1 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
      have := Minimality.T24.M4.det3_frame x 1 0 0 0 1 0 0 0 1
      simpa using this
    rw [h1]
    exact mul_self_pos.mpr h
  have hK_eq := frame_K_eq F (hY_eq ▸ H)
  rw [← hY_eq] at hK_eq
  have hK_prod : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) *
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) =
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) *
        det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * KY Y := by
    rw [hK_eq]; ring
  have hN_40 : ⟪F.N 5, x 4 - x 0⟫ < 0 ↔ 1 < Y 4 0 := by
    rw [N5_dot_eq F (hY_eq ▸ H) 4 0, ← hY_eq, H.hY0]; simp; constructor
    · intro h; nlinarith [h50]
    · intro h; nlinarith [h50]
  have hN_50 : ⟪F.N 5, x 5 - x 0⟫ < 0 ↔ 1 < Y 5 0 := by
    rw [N5_dot_eq F (hY_eq ▸ H) 5 0, ← hY_eq, H.hY0]; simp; constructor
    · intro h; nlinarith [h50]
    · intro h; nlinarith [h50]
  have hN_34 : ⟪F.N 5, x 3 - x 4⟫ < 0 ↔ Y 4 0 < Y 3 0 := by
    rw [N5_dot_eq F (hY_eq ▸ H) 3 4, ← hY_eq]; constructor
    · intro h; nlinarith [h50]
    · intro h; nlinarith [h50]
  have hN_35 : ⟪F.N 5, x 3 - x 5⟫ < 0 ↔ Y 5 0 < Y 3 0 := by
    rw [N5_dot_eq F (hY_eq ▸ H) 3 5, ← hY_eq]; constructor
    · intro h; nlinarith [h50]
    · intro h; nlinarith [h50]
  have hK_not_neg : ¬ (KY Y < 0) := by
    intro hK
    have hs_gt : 1 < s ∧ Y 3 0 ≤ Y 4 0 := by
      by_contra hcon
      apply hnotQ
      refine ⟨fun _ => ⟨fun _ => hN_50.mpr hd1, fun hs1 => hN_34.mpr (by
        by_contra hle; push Not at hle; exact hcon ⟨hs1, hle⟩)⟩, ?_, ?_⟩
      · intro hpos; exfalso
        rw [hK_prod] at hpos
        nlinarith [mul_neg_of_pos_of_neg hdet_sq hK]
      · intro hzero; exfalso
        have h1 : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) *
            det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 0 := by
          rw [hzero, zero_mul]
        rw [hK_prod] at h1
        nlinarith [mul_neg_of_pos_of_neg hdet_sq hK]
    have hqb : Y 4 1 < Y 3 1 := by
      have : Y 3 1 - Y 4 1 = (s - 1) * Y 4 1 + t * Y 5 1 := by linarith [e.2.1]
      nlinarith [H.p41, H.p51, H.ht]
    have hrc : Y 4 2 < Y 3 2 := by
      have : Y 3 2 - Y 4 2 = (s - 1) * Y 4 2 + t * Y 5 2 := by linarith [e.2.2]
      nlinarith [H.p42, H.p52, H.ht]
    exact hnotS2 ⟨hs_gt.2, hqb.le, hrc.le, Or.inr hrc⟩
  have hK_nonneg : 0 ≤ KY Y := le_of_not_gt hK_not_neg
  have ha_le : Y 4 0 ≤ 1 ∧ (0 < KY Y ∨ t ≤ 1 → Y 3 0 ≤ Y 5 0) := by
    rcases lt_or_eq_of_le hK_nonneg with hKpos | hKzero
    · by_cases ht1 : t ≤ 1
      · have ha1 : Y 4 0 ≤ 1 := by
          by_contra ha_gt; push Not at ha_gt
          apply hnotQ
          refine ⟨fun hneg => by exfalso; rw [hK_prod] at hneg; nlinarith [mul_pos hdet_sq hKpos],
            fun _ => ⟨fun _ => hN_40.mpr ha_gt, fun ht_gt => absurd ht1 (not_le.mpr ht_gt)⟩,
            fun hzero => by
              exfalso
              have h1 : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) *
                  det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 0 := by rw [hzero, zero_mul]
              rw [hK_prod] at h1
              nlinarith [mul_pos hdet_sq hKpos]⟩
        refine ⟨ha1, fun _ => ?_⟩
        have hpd : Y 3 0 - Y 5 0 = s * (Y 4 0 - 1) + (t - 1) * (Y 5 0 - 1) := by linarith [e.1]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr ha1),
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht1) (sub_pos.mpr hd1).le]
      · push Not at ht1
        have hpd : Y 3 0 ≤ Y 5 0 := by
          by_contra hpd_gt; push Not at hpd_gt
          apply hnotQ
          refine ⟨fun hneg => by exfalso; rw [hK_prod] at hneg; nlinarith [mul_pos hdet_sq hKpos],
            fun _ => ⟨fun ht_le => absurd ht_le (not_le.mpr ht1), fun _ => hN_35.mpr hpd_gt⟩,
            fun hzero => by
              exfalso
              have h1 : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) *
                  det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 0 := by rw [hzero, zero_mul]
              rw [hK_prod] at h1
              nlinarith [mul_pos hdet_sq hKpos]⟩
        refine ⟨?_, fun _ => hpd⟩
        have hpd_eq : Y 3 0 - Y 5 0 = s * (Y 4 0 - 1) + (t - 1) * (Y 5 0 - 1) := by linarith [e.1]
        nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hd1)]
    · have ha1 : Y 4 0 ≤ 1 := by
        by_contra ha_gt; push Not at ha_gt
        apply hnotQ
        refine ⟨fun hneg => by exfalso; rw [hK_prod] at hneg; nlinarith [hKzero],
          fun hpos => by exfalso; rw [hK_prod] at hpos; nlinarith [hKzero],
          fun _ => ⟨hN_40.mpr ha_gt, hN_50.mpr hd1⟩⟩
      refine ⟨ha1, fun h => ?_⟩
      rcases h with hKpos | ht1
      · exfalso; linarith
      · have hpd_eq : Y 3 0 - Y 5 0 = s * (Y 4 0 - 1) + (t - 1) * (Y 5 0 - 1) := by linarith [e.1]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr ha1),
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht1) (sub_pos.mpr hd1).le]
  exact ⟨hK_nonneg, ha_le.1, ha_le.2⟩

/-- `hE50v1` from `Facts Y s t` and `Y 3 0 ≤ Y 5 0`. -/
theorem hE50v1_of_seam {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hpd : Y 3 0 ≤ Y 5 0) :
    0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1 := by
  have e := e3 H
  have hid : Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1 =
      Y 5 0 * s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det + Y 5 2 * (Y 5 0 - Y 3 0) := by
    simp only [FF, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, e.1, e.2.1, e.2.2]
    ring
  rw [hid]
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos H.p50 H.hs) H.a1)
    (mul_nonneg H.p52.le (sub_nonneg.mpr hpd))

/-- `hE50v6` from `Facts Y s t` and `Y 3 0 ≤ Y 5 0`. -/
theorem hE50v6_of_seam {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hpd : Y 3 0 ≤ Y 5 0) :
    0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y := by
  have e := e3 H
  have hid : Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y =
      Y 5 0 * s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det +
        (Y 5 0 - Y 3 0) * (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
    simp only [FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6, e.1, e.2.1, e.2.2]
    ring
  rw [hid]
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos H.p50 H.hs) H.a6)
    (mul_nonneg (sub_nonneg.mpr hpd) (neg_pos.mpr H.c6).le)

/-- `hE46v3` from `Facts Y s t` and `Y 3 0 ≤ Y 5 0`. -/
theorem hE46v3_of_seam {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hpd : Y 3 0 ≤ Y 5 0) :
    0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4 := by
  have e := e3 H
  have hid : (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4 =
      Y 3 0 * (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det +
        (Y 5 0 - Y 3 0) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
    simp only [FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6, e.1, e.2.1, e.2.2]
    ring
  rw [hid]
  exact add_pos_of_pos_of_nonneg (mul_pos H.p30 H.e5) (mul_nonneg (sub_nonneg.mpr hpd) H.d4.le)

/-- For `t < 1`, `g = 0` and `0 ≤ KY` give `FacetCellF F` at facet `3` (`G = 0345`)
via `u = (x 5 - x 2) + ε • (x 1 - x 2)`. -/
theorem facetCellF_of_seam_t_lt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
                       frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
                       frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det = 0)
    (hK : 0 ≤ KY (frameY x 1 0 2 6)) (htlt : t < 1) : FacetCellF F := by
  obtain ⟨Y, hY_eq⟩ : ∃ Y, Y = frameY x 1 0 2 6 := ⟨_, rfl⟩
  have H : Facts Y s t := hY_eq ▸ facts_of_fac F hs ht hx3
  have e := e3 H
  rw [← hY_eq] at hg hK
  have ha6_gt : Y 4 0 + Y 4 1 + Y 4 2 - 1 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    have hgid : t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det =
        (Y 4 0 + Y 4 1 + Y 4 2 - 1) - (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6, e.1, e.2.1, e.2.2]
      ring
    rw [hg, sub_zero] at hgid
    nlinarith [mul_pos (sub_pos.mpr htlt) H.a6]
  have he5_gt : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det <
      (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det := by
    have hid : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det -
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det =
        t * KY Y + (s + t - 1) * ((1 - t) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det -
          (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) := by
      simp only [KY, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6, e.1, e.2.1, e.2.2]
      ring
    rw [hg, sub_zero] at hid
    have : 0 < (s + t - 1) * ((1 - t) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) :=
      mul_pos H.hst (mul_pos (sub_pos.mpr htlt) H.a6)
    linarith [mul_nonneg H.ht.le hK]
  -- Relation on facet 4 (046): b * (f4(x5) - f4(x2)) = (a6 - (a + b + c - 1)) * f4(x1)
  have hrel4 : Y 4 1 * (F.f 4 (x 5) - F.f 4 (x 2)) =
      ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det -
        (Y 4 0 + Y 4 1 + Y 4 2 - 1)) * F.f 4 (x 1) := by
    let c1 := -(Y 4 1 * (1 - Y 5 0 - Y 5 1 - Y 5 2) - (Y 5 1 - 1) * (1 - Y 4 0 - Y 4 1 - Y 4 2))
    let c6 := -(Y 4 1 * Y 5 2 - (Y 5 1 - 1) * Y 4 2)
    let c4 := -(Y 5 1 - 1)
    let c5 := Y 4 1
    let c2 := -Y 4 1
    let c0 := -(c1 + c2 + c4 + c5 + c6)
    let c : Fin 7 → ℝ := ![c0, c1, c2, 0, c4, c5, c6]
    have hc : ∑ i, c i • frameY x 1 0 2 6 i = 0 := by
      rw [← hY_eq]
      ext j
      simp only [c, c0, c1, c2, c4, c5, c6, Fin.sum_univ_seven, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply, H.hY0, H.hY1, H.hY2, H.hY6]
      fin_cases j <;> simp <;> ring
    have h := rel_f F c hc 4
    simp only [Fin.sum_univ_seven, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at h
    have hid : ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det -
        (Y 4 0 + Y 4 1 + Y 4 2 - 1)) = -c1 := by
      simp only [c1, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]
      ring
    rw [hid]
    dsimp [c0, c1, c2, c4, c5, c6] at h ⊢
    linarith
  -- Relation on facet 8 (346): e0 * (f8(x5) - f8(x2)) = (e5 - d4) * f8(x0)
  have hrel8 : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det * (F.f 8 (x 5) - F.f 8 (x 2)) =
      ((Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det -
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) * F.f 8 (x 0) := by
    let v0 : Fin 3 → ℝ := Y 5 - Y 2
    let v1 : Fin 3 → ℝ := Y 0 - Y 6
    let v2 : Fin 3 → ℝ := Y 3 - Y 6
    let v3 : Fin 3 → ℝ := Y 4 - Y 6
    let α0 := (Matrix.of ![v1, v2, v3]).det
    let α1 := (Matrix.of ![v0, v2, v3]).det
    let α2 := (Matrix.of ![v0, v1, v3]).det
    let α3 := (Matrix.of ![v0, v1, v2]).det
    let c : Fin 7 → ℝ := ![-α1, 0, -α0, α2, -α3, α0, α1 - α2 + α3]
    have hc : ∑ i, c i • frameY x 1 0 2 6 i = 0 := by
      rw [← hY_eq]
      ext j
      fin_cases j <;> simp only [c, Fin.sum_univ_seven, α0, α1, α2, α3, v0, v1, v2, v3,
        Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        H.hY0, H.hY1, H.hY2, H.hY6] <;> simp <;> ring
    have h := rel_f F c hc 8
    simp only [Fin.sum_univ_seven, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at h
    have hα0 : α0 = (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det := by
      simp only [α0, v1, v2, v3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]
      ring
    have hα1 : α1 = (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det -
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
      simp only [α1, v0, v2, v3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6]
      ring
    rw [← hα0, ← hα1]
    linarith
  have n41 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have n80 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have h4_neg : F.f 4 (x 5) - F.f 4 (x 2) < 0 := by
    have : Y 4 1 * (F.f 4 (x 5) - F.f 4 (x 2)) < 0 := by
      rw [hrel4]; exact mul_neg_of_pos_of_neg (sub_pos.mpr ha6_gt) n41
    exact (mul_neg_iff.mp this).elim (fun h => h.2) (fun h => absurd H.p41 (not_lt.mpr h.1.le))
  have h8_neg : F.f 8 (x 5) - F.f 8 (x 2) < 0 := by
    have : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det * (F.f 8 (x 5) - F.f 8 (x 2)) < 0 := by
      rw [hrel8]; exact mul_neg_of_pos_of_neg (sub_pos.mpr he5_gt) n80
    exact (mul_neg_iff.mp this).elim (fun h => h.2) (fun h => absurd H.e0 (not_lt.mpr h.1.le))
  have n32 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have n61 : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  have n21 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  let c1 := -F.f 3 (x 2)
  let c2 := -(F.f 4 (x 5) - F.f 4 (x 2))
  let c3 := -(F.f 8 (x 5) - F.f 8 (x 2))
  have hc1 : 0 < c1 := neg_pos.mpr n32
  have hc2 : 0 < c2 := neg_pos.mpr h4_neg
  have hc3 : 0 < c3 := neg_pos.mpr h8_neg
  let k1 := F.f 3 (x 1) - F.f 3 (x 2)
  let k2 := F.f 4 (x 1) - F.f 4 (x 2)
  let k3 := F.f 8 (x 1) - F.f 8 (x 2)
  have hden : 0 < 2 * (1 + |k1| + |k2| + |k3|) := by positivity
  let ε := min c1 (min c2 c3) / (2 * (1 + |k1| + |k2| + |k3|))
  have hεpos : 0 < ε := div_pos (lt_min hc1 (lt_min hc2 hc3)) hden
  have hE : ε * (2 * (1 + |k1| + |k2| + |k3|)) = min c1 (min c2 c3) := by
    dsimp [ε]; field_simp
  have hm1 : min c1 (min c2 c3) ≤ c1 := min_le_left _ _
  have hm2 : min c1 (min c2 c3) ≤ c2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : min c1 (min c2 c3) ≤ c3 := (min_le_right _ _).trans (min_le_right _ _)
  let u : ℝ³ := (x 5 - x 2) + ε • (x 1 - x 2)
  have hin : ∀ k, ⟪F.N k, u⟫ = (F.f k (x 5) - F.f k (x 2)) + ε * (F.f k (x 1) - F.f k (x 2)) := by
    intro k
    dsimp [u]
    rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub]
  refine ⟨3, u, ?_, fun k hk => ?_⟩
  · rw [hin, F.zero 3 5 (by decide), zero_sub]
    have e1 := mul_le_mul_of_nonneg_left (neg_abs_le k1) hεpos.le
    have a1 := mul_nonneg hεpos.le (abs_nonneg k1)
    have a2 := mul_nonneg hεpos.le (abs_nonneg k2)
    have a3 := mul_nonneg hεpos.le (abs_nonneg k3)
    dsimp [c1, k1] at *; nlinarith
  · have hk' : k = 4 ∨ k = 8 ∨ k = 6 ∨ k = 2 := by simpa [nb] using hk
    rcases hk' with rfl | rfl | rfl | rfl
    · rw [hin]
      have e2 := mul_le_mul_of_nonneg_left (le_abs_self k2) hεpos.le
      have a1 := mul_nonneg hεpos.le (abs_nonneg k1)
      have a2 := mul_nonneg hεpos.le (abs_nonneg k2)
      have a3 := mul_nonneg hεpos.le (abs_nonneg k3)
      dsimp [c2, k2] at *; nlinarith
    · rw [hin]
      have e3 := mul_le_mul_of_nonneg_left (le_abs_self k3) hεpos.le
      have a1 := mul_nonneg hεpos.le (abs_nonneg k1)
      have a2 := mul_nonneg hεpos.le (abs_nonneg k2)
      have a3 := mul_nonneg hεpos.le (abs_nonneg k3)
      dsimp [c3, k3] at *; nlinarith
    · rw [hin, F.zero 6 5 (by decide), F.zero 6 2 (by decide), sub_self, zero_add]
      exact mul_neg_of_pos_of_neg hεpos (by linarith)
    · rw [hin, F.zero 2 5 (by decide), F.zero 2 2 (by decide), sub_self, zero_add]
      exact mul_neg_of_pos_of_neg hεpos (by linarith)

/-- `hE46v1` is derived unconditionally on the true seam domain. -/
theorem hE46v1_of_seam {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
                       frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
                       frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det = 0)
    (hd1 : 1 < frameY x 1 0 2 6 5 0) (hq1 : 1 < frameY x 1 0 2 6 3 1)
    (hnotS2 : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧
                 frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
                 frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
                 (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨
                  frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hnotQ : ¬ Q45.Q45HalfHyp F s t) (hnotFC : ¬ FacetCellF F)
    (hpd : frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 5 0) :
    0 < frameY x 1 0 2 6 4 0 * (DD (frameY x 1 0 2 6) -
      (frameY x 1 0 2 6 5 0 * frameY x 1 0 2 6 3 2 -
       frameY x 1 0 2 6 5 2 * frameY x 1 0 2 6 3 0)) := by
  obtain ⟨Y, hY_eq⟩ : ∃ Y, Y = frameY x 1 0 2 6 := ⟨_, rfl⟩
  have H : Facts Y s t := hY_eq ▸ facts_of_fac F hs ht hx3
  have e := e3 H
  obtain ⟨hK_nonneg, _⟩ := q45_conseq F hs ht hx3 hd1 hnotS2 hnotQ
  rw [← hY_eq] at hq1 hpd hK_nonneg ⊢
  by_contra hle; push Not at hle
  have hsub : DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0) ≤ 0 := by
    by_contra hgt; push Not at hgt
    linarith [mul_pos H.p40 hgt]
  have hid : DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0) =
      Y 5 0 * (Y 3 1 - 1) + Y 3 0 * (1 - Y 5 1) := by
    simp only [DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6]
    ring
  rw [hid] at hsub
  have hqe : Y 3 1 ≤ Y 5 1 := by
    nlinarith [mul_pos H.p50 (sub_pos.mpr hq1), H.p30]
  have htlt : t < 1 := by
    have : (1 - t) * Y 5 1 = s * Y 4 1 + (Y 5 1 - Y 3 1) := by linarith [e.2.1]
    have hpos : 0 < (1 - t) * Y 5 1 := by linarith [mul_pos H.hs H.p41]
    have : 0 < 1 - t := (mul_pos_iff_of_pos_right H.p51).mp hpos
    linarith
  exact hnotFC (facetCellF_of_seam_t_lt_one F hs ht hx3 hg (hY_eq ▸ hK_nonneg) htlt)

/-- `htdp` is derived on the true seam domain once `hdp : Y 3 0 < Y 5 0` holds. -/
theorem htdp_of_seam {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
                       frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
                       frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det = 0)
    (hd1 : 1 < frameY x 1 0 2 6 5 0)
    (hnotS2 : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧
                 frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
                 frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
                 (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨
                  frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hnotQ : ¬ Q45HalfHyp F s t) (hnotFC : ¬ FacetCellF F)
    (hdp : frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 5 0) :
    frameY x 1 0 2 6 3 0 < t * frameY x 1 0 2 6 5 0 := by
  obtain ⟨hK_nonneg, _⟩ := q45_conseq F hs ht hx3 hd1 hnotS2 hnotQ
  by_cases ht_ge : 1 ≤ t
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht_ge) (by linarith : 0 < frameY x 1 0 2 6 5 0).le]
  · push Not at ht_ge
    exfalso
    exact hnotFC (facetCellF_of_seam_t_lt_one F hs ht hx3 hg hK_nonneg ht_ge)

/-- `hE04v6` is derived on the true seam domain whenever `t < 1` (via `¬ FacetCellF F`),
or when `1 ≤ t` via `hge1`. -/
theorem hE04v6_of_seam {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
                       frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
                       frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det = 0)
    (hd1 : 1 < frameY x 1 0 2 6 5 0)
    (hnotS2 : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧
                 frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
                 frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
                 (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨
                  frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hnotQ : ¬ Q45HalfHyp F s t) (hnotFC : ¬ FacetCellF F)
    (hge1 : 1 ≤ t → 0 < (t * frameY x 1 0 2 6 5 0 - frameY x 1 0 2 6 3 0) * FF (frameY x 1 0 2 6) 0 -
      s * (1 - frameY x 1 0 2 6 4 0) * DD (frameY x 1 0 2 6)) :
    0 < (t * frameY x 1 0 2 6 5 0 - frameY x 1 0 2 6 3 0) * FF (frameY x 1 0 2 6) 0 -
      s * (1 - frameY x 1 0 2 6 4 0) * DD (frameY x 1 0 2 6) := by
  obtain ⟨hK_nonneg, _⟩ := q45_conseq F hs ht hx3 hd1 hnotS2 hnotQ
  by_cases ht_ge : 1 ≤ t
  · exact hge1 ht_ge
  · push Not at ht_ge
    exfalso
    exact hnotFC (facetCellF_of_seam_t_lt_one F hs ht hx3 hg hK_nonneg ht_ge)

/-- `hE04v1` is derived unconditionally on the true seam domain once `hdp : Y 3 0 < Y 5 0` holds. -/
theorem hE04v1_of_dp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
                       frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
                       frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det = 0)
    (hd1 : 1 < frameY x 1 0 2 6 5 0)
    (hnotS2 : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧
                 frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
                 frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
                 (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨
                  frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hnotQ : ¬ Q45HalfHyp F s t) (hnotFC : ¬ FacetCellF F)
    (hdp : frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 5 0) :
    0 < (t - 1) * FF (frameY x 1 0 2 6) 0 +
      s * (1 - frameY x 1 0 2 6 4 0) * (FF (frameY x 1 0 2 6) 0 - FF (frameY x 1 0 2 6) 1) := by
  obtain ⟨Y, hY_eq⟩ : ∃ Y, Y = frameY x 1 0 2 6 := ⟨_, rfl⟩
  have H : Facts Y s t := hY_eq ▸ facts_of_fac F hs ht hx3
  have e := e3 H
  obtain ⟨hK_nonneg, ha1, _⟩ := q45_conseq F hs ht hx3 hd1 hnotS2 hnotQ
  rw [← hY_eq] at hg ha1 hdp hd1 hK_nonneg ⊢
  have hac : 0 < Y 4 0 + Y 4 2 - 1 := by
    by_cases ht1 : 1 ≤ t
    · have h0 : -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det =
          (Y 4 0 + Y 4 2 - 1) * (t * Y 5 1 - 1) - Y 4 1 * (1 + t * (Y 5 0 + Y 5 2 - 1)) := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6, e.1, e.2.1, e.2.2]
        ring
      have hid : (Y 4 0 + Y 4 2 - 1) * (t * Y 5 1 - 1) - Y 4 1 * (1 + t * (Y 5 0 + Y 5 2 - 1)) = 0 := by
        linarith [hg, h0]
      by_contra hle; push Not at hle
      have he_lt : Y 5 1 < 1 := by
        by_contra he_ge; push Not at he_ge
        have hte : 0 ≤ t * Y 5 1 - 1 := by nlinarith
        have h1 : (Y 4 0 + Y 4 2 - 1) * (t * Y 5 1 - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hte
        have h2 : 0 < Y 4 1 * (1 + t * (Y 5 0 + Y 5 2 - 1)) :=
          mul_pos H.p41 (by nlinarith [H.p50, H.p52, hd1])
        linarith
      have ha6_le : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det ≤ 0 := by
        have ha6_id : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det =
            Y 5 1 * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 5 0 + Y 5 2 - 1) := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]
          ring
        rw [ha6_id]
        have h1 : Y 5 1 * (Y 4 0 + Y 4 2 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos H.p51.le hle
        have h2 : 0 < Y 4 1 * (Y 5 0 + Y 5 2 - 1) :=
          mul_pos H.p41 (by linarith [H.p50, H.p52, hd1])
        linarith
      linarith [H.a6]
    · push Not at ht1
      exfalso
      exact hnotFC (facetCellF_of_seam_t_lt_one F hs ht hx3 (hY_eq ▸ hg) (hY_eq ▸ hK_nonneg) ht1)
  by_cases ht_gt : 1 < t
  · by_cases hA1 : 0 ≤ Y 4 2 * (Y 5 1 - 1) - Y 4 1 * Y 5 2
    · have hid : (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1) =
          s * ((t - 1) * (Y 4 2 * (Y 5 0 - 1) + (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) +
            s * (1 - Y 4 0) * (Y 4 2 * (Y 5 1 - 1) - Y 4 1 * Y 5 2)) := by
        simp only [FF, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6,
          e.1, e.2.1, e.2.2]
        ring
      rw [hid]
      have hB1 : 0 < (t - 1) * (Y 4 2 * (Y 5 0 - 1) +
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) :=
        mul_pos (sub_pos.mpr ht_gt) (add_pos (mul_pos H.p42 (sub_pos.mpr hd1)) H.a1)
      have hA1' : 0 ≤ s * (1 - Y 4 0) * (Y 4 2 * (Y 5 1 - 1) - Y 4 1 * Y 5 2) :=
        mul_nonneg (mul_nonneg H.hs.le (sub_nonneg.mpr ha1)) hA1
      exact mul_pos H.hs (add_pos_of_pos_of_nonneg hB1 hA1')
    · push Not at hA1
      have hmul : 0 < (Y 4 0 + Y 4 2 - 1) * ((t - 1) * FF Y 0 +
          s * (1 - Y 4 0) * (FF Y 0 - FF Y 1)) := by
        have hgid : (Y 4 0 + Y 4 2 - 1) * (t * Y 5 1 - 1) -
            Y 4 1 * (1 + t * (Y 5 0 + Y 5 2 - 1)) = 0 := by
          have h0 : -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det =
              (Y 4 0 + Y 4 2 - 1) * (t * Y 5 1 - 1) -
                Y 4 1 * (1 + t * (Y 5 0 + Y 5 2 - 1)) := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6,
              e.1, e.2.1, e.2.2]
            ring
          linarith [hg]
        have hid : (Y 4 0 + Y 4 2 - 1) * ((t - 1) * FF Y 0 +
            s * (1 - Y 4 0) * (FF Y 0 - FF Y 1)) =
            s * (Y 4 0 + Y 4 2 - 1) * (-Y 3 0) * (Y 4 2 * (Y 5 1 - 1) - Y 4 1 * Y 5 2) +
            s * Y 5 0 * Y 4 1 * (Y 4 2 * (1 + t * (Y 5 0 - 1)) + t * Y 5 2 * (1 - Y 4 0)) +
            s * Y 4 2 * Y 5 0 * ((Y 4 0 + Y 4 2 - 1) * (t * Y 5 1 - 1) -
              Y 4 1 * (1 + t * (Y 5 0 + Y 5 2 - 1))) := by
          simp only [FF, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6,
            e.1, e.2.1, e.2.2]
          ring
        rw [hgid, mul_zero, add_zero] at hid
        rw [hid]
        have h1 : 0 < s * (Y 4 0 + Y 4 2 - 1) * (-Y 3 0) * (Y 4 2 * (Y 5 1 - 1) - Y 4 1 * Y 5 2) := by
          have : 0 < (-Y 3 0) * (Y 4 2 * (Y 5 1 - 1) - Y 4 1 * Y 5 2) :=
            mul_pos_of_neg_of_neg (neg_neg_of_pos H.p30) hA1
          nlinarith [mul_pos H.hs hac]
        have h2 : 0 < s * Y 5 0 * Y 4 1 *
            (Y 4 2 * (1 + t * (Y 5 0 - 1)) + t * Y 5 2 * (1 - Y 4 0)) :=
          mul_pos (mul_pos (mul_pos H.hs H.p50) H.p41)
            (add_pos_of_pos_of_nonneg (mul_pos H.p42 (by nlinarith [hd1, ht_gt]))
              (mul_nonneg (mul_nonneg H.ht.le H.p52.le) (sub_nonneg.mpr ha1)))
        linarith
      exact (mul_pos_iff_of_pos_left hac).mp hmul
  · push Not at ht_gt
    rcases lt_or_eq_of_le ht_gt with htlt | rfl
    · exfalso
      exact hnotFC (facetCellF_of_seam_t_lt_one F hs ht hx3 (hY_eq ▸ hg) (hY_eq ▸ hK_nonneg) htlt)
    · have ha_lt : Y 4 0 < 1 := by
        rcases lt_or_eq_of_le ha1 with halt | haeq
        · exact halt
        · exfalso
          have : Y 3 0 = Y 5 0 := by
            have := e.1; rw [haeq] at this; linarith
          linarith
      have hF01 : 0 < FF Y 0 - FF Y 1 := by
        have hF01_id : (Y 4 0 + Y 4 2 - 1) * (FF Y 0 - FF Y 1) =
            s * Y 4 1 * (Y 4 2 * Y 5 0 + Y 5 2 * (1 - Y 4 0)) +
              (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) * (s * Y 4 2) := by
          simp only [FF, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6,
            e.1, e.2.1, e.2.2]
          ring
        rw [hg, neg_zero, zero_mul, add_zero] at hF01_id
        have hrhs : 0 < s * Y 4 1 * (Y 4 2 * Y 5 0 + Y 5 2 * (1 - Y 4 0)) :=
          mul_pos (mul_pos H.hs H.p41)
            (add_pos (mul_pos H.p42 H.p50) (mul_pos H.p52 (sub_pos.mpr ha_lt)))
        exact (mul_pos_iff_of_pos_left hac).mp (by linarith)
      simp only [sub_self, zero_mul, zero_add]
      exact mul_pos (mul_pos H.hs (sub_pos.mpr ha_lt)) hF01

/-- True-domain seam corollary of `SeamRowC05264S.s225_of_seam`:
derives `hE50v1`, `hE50v6`, `hE46v3`, `hE46v1`, `hE04v1`, `htdp`, `hE04v6` (when `t ≤ 1` or passed via
`hgt1_E04v6`), and `hE46v5`, retaining only `hdp`, `htK : t ≠ 1 ∨ KY ≠ 0`, `hgt1_E04v6`,
and the three conv literals (`hS1`, `hM0`, `hM1`). -/
theorem s225_of_true_seam {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
                       frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
                       frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det = 0)
    (hd1 : 1 < frameY x 1 0 2 6 5 0) (hq1 : 1 < frameY x 1 0 2 6 3 1)
    (hnotS2 : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧
                 frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
                 frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
                 (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨
                  frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hnotQ : ¬ Q45HalfHyp F s t) (hnotFC : ¬ FacetCellF F)
    (hdp : frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 5 0)
    (hge1_E04v6 : 1 ≤ t → 0 < (t * frameY x 1 0 2 6 5 0 - frameY x 1 0 2 6 3 0) * FF (frameY x 1 0 2 6) 0 -
      s * (1 - frameY x 1 0 2 6 4 0) * DD (frameY x 1 0 2 6))
    (hS1 : -(Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
                          frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
                          frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0]).det ≤
      (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
                   frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
                   frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0]).det)
    (hM0 : 0 ≤ MM (frameY x 1 0 2 6))
    (hM1 : MM (frameY x 1 0 2 6) ≤ -(Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
                                                   frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
                                                   frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image (frameY x 1 0 2 6)).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigS (frameY x 1 0 2 6)) ⬝ᵥ rhoS (frameY x 1 0 2 6) := by
  have H := facts_of_fac F hs ht hx3
  exact s225_of_seam H hg hdp
    (htdp_of_seam F hs ht hx3 hg hd1 hnotS2 hnotQ hnotFC hdp)
    (hE50v1_of_seam H hdp.le)
    (hE50v6_of_seam H hdp.le)
    (hE04v1_of_dp F hs ht hx3 hg hd1 hnotS2 hnotQ hnotFC hdp)
    (hE04v6_of_seam F hs ht hx3 hg hd1 hnotS2 hnotQ hnotFC hge1_E04v6)
    (hE46v1_of_seam F hs ht hx3 hg hd1 hq1 hnotS2 hnotQ hnotFC hdp.le)
    (hE46v3_of_seam H hdp.le)
    hS1 hM0 hM1 E hE hnot

/-- Exact rational `p = d` point satisfying `SeamShape` and `¬ Q45HalfHyp` (in frame form)
with `Y 3 0 = Y 5 0` (also satisfies `¬ FacetCellF`, verified by C++ 9-facet sweep). -/
theorem obstruction_pd :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), SeamShape Y s t ∧
      ¬ ((KY Y < 0 → (s ≤ 1 → 1 < Y 5 0) ∧ (1 < s → Y 4 0 < Y 3 0)) ∧
         (0 < KY Y → (t ≤ 1 → 1 < Y 4 0) ∧ (1 < t → Y 5 0 < Y 3 0)) ∧
         (KY Y = 0 → 1 < Y 4 0 ∧ 1 < Y 5 0)) ∧
      Y 3 0 = Y 5 0 := by
  let Y : Fin 7 → Fin 3 → ℝ :=
    ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![3/2, 7/2, 9/4], ![1/2, 1/2, 5/4], ![3/2, 3/2, 1/2], ![0, 0, 1]]
  refine ⟨Y, 1, 2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> norm_num [Y]
    all_goals norm_num [Y, Matrix.det_fin_three]
  all_goals norm_num [Y, KY, Matrix.det_fin_three]

end Minimality.SeamRowC05264T
