module

public import Minimality.SeamRowC05264U

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-!
# Seam row C05264: the three open strata of HT168 (`SeamRowC05264V`)

1. **Stratum (i) `t = 1` (`E04v6 = 0`) — CLOSED by `dirS`**:
   `rho_closure_t1` & `s225_of_true_seam_t1`: when `t = 1`, `g = 0`, `1 < q`, and `p < d`,
   `cell_406` and `cell_640` vanish along with `cell_523` and `cell_261`, and `SeamRowC05264`'s
   existing direction `dirS Y` is strictly positive on all four (`2 * (Y 4 0 + Y 4 2 - 1) * FF Y 1 > 0`
   on `406` and `640`).
2. **Stratum (iii) `p = d` (`Y 3 0 = Y 5 0`) — CLOSED by `d = ![1, 0, 0]`**:
   `rho_closure_pd` & `s225_of_true_seam_pd`: at `p = d` (`1 < t`), the six vanishing cells are
   `053`, `054`, `523`, `261`, `403`, `405`, and `d = ![1, 0, 0]` (`Y 0 - Y 1`) gives
   `s * a1`, `a1`, `FF Y 1`, `1`, `t * a1`, `a1` — all strictly positive by `Facts`.
   `s225_of_true_seam_all` combines `p < d` (all `t`) and `p = d` (`1 < t`).
3. **Stratum (ii) `K = 0 & t > 1 & p > d` — Obstruction**:
   `neg_four_cells_pgtd`: for `rhoS`, `cell_053`, `cell_054`, `cell_403`, `cell_405` are all `< 0`,
   so `SeamRowC05264` (`mem_closure_cellSet_dir` for `rhoS`) fails.
   `obstruction_pgtd_lam2_pos`: in-domain rational point (`s = 1/2, t = 2`,
   `Y 4 = (1/4, 1/24, 15/16)`, `Y 5 = (3/2, 3/4, 1/8)`, `Y 3 = (13/8, 73/48, 23/32)`)
   satisfying `SeamShape`, `¬ Q45HalfHyp`, `KY = 0`, `1 < t`, `p > d`, `0 < LamD Y`, `0 < Lam_2 Y`
   (and `¬ FacetCellF` verified by C++ 9-facet sweep).
-/

namespace Minimality.SeamRowC05264V

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Z0 Minimality.T24.ResidueRows Minimality.T24.TailCerts Minimality.T24.Q45
  Minimality.T24.M4 Minimality.TailRowsE Minimality.Frame Minimality.TailFlipFacet
  Minimality.TailLam2Neg
open Minimality.SeamRowC05264 Minimality.SeamRowC05264S Minimality.SeamRowC05264T
  Minimality.SeamRowC05264U



/-! ## Stratum (i): `t = 1` (`E04v6 = 0`), closed by `dirS` -/

theorem rho_closure_t1 {Y : Fin 7 → Fin 3 → ℝ} {s : ℝ} (H : Facts Y s 1)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det = 0)
    (hq1 : 1 < Y 3 1) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < 1 * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (1 - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yS Y)) ∧
      rhoS Y ∈ closure (cellSet (Finset.univ.image Y) (yS Y)) := by
  have e := e3 H
  have hE04v6_0 : (1 * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y = 0 :=
    hE04v6_eq_one_zero H hg
  have hac : 0 < Y 4 0 + Y 4 2 - 1 := by
    have hgid : (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1) = Y 4 1 * (Y 3 0 + Y 3 2) -
        (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
      ring
    rw [hg, sub_zero] at hgid
    have hrhs : 0 < Y 4 1 * (Y 3 0 + Y 3 2) := mul_pos H.p41 (add_pos H.p30 H.p32)
    have hq1' : 0 < Y 3 1 - 1 := sub_pos.mpr hq1
    nlinarith
  have hdir406 : 0 < (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, dirS Y]).det := by
    have hid : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, dirS Y]).det =
        2 * (Y 4 0 + Y 4 2 - 1) * FF Y 1 +
        (-Y 4 2 * s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) := by
      simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [hid, hg, mul_zero, add_zero]
    exact mul_pos (mul_pos two_pos hac) H.f1
  have hdir640 : 0 < (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, dirS Y]).det := by
    have heq : (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, dirS Y]).det =
        (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, dirS Y]).det := by
      simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [heq]; exact hdir406
  refine mem_closure_cellSet_dir (d := dirS Y) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc5 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
    try (rw [show yS Y (0 + 1) = Y 5 from rfl])
    try (rw [show yS Y (1 + 1) = Y 2 from rfl])
    try (rw [show yS Y (2 + 1) = Y 6 from rfl])
    try (rw [show yS Y (3 + 1) = Y 4 from rfl])
    try (rw [show yS Y (4 + 1) = Y 0 from rfl])
    try (rw [show yS Y 0 = Y 0 from rfl])
    try (rw [show yS Y 1 = Y 5 from rfl])
    try (rw [show yS Y 2 = Y 2 from rfl])
    try (rw [show yS Y 3 = Y 6 from rfl])
    try (rw [show yS Y 4 = Y 4 from rfl])
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, rhoS Y]).det = Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact hE50v1
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, rhoS Y]).det = Y 5 0 * FF Y 0 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p50 H.f0
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, rhoS Y]).det = (Y 5 0 - Y 3 0) * FF Y 0 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos (sub_pos.mpr hdp) H.f0
  · refine Or.inl ?_
    have h : s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rhoS Y]).det = (Y 5 0 - Y 3 0) * FF Y 0 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact mul_pos (sub_pos.mpr hdp) H.f0)
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, rhoS Y]).det = Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact hE50v6
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 2 - Y 5, Y 0 - Y 5, rhoS Y]).det = Y 5 0 * FF Y 0 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p50 H.f0
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, rhoS Y]).det = Y 5 0 * FF Y 1 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p50 H.f1
  · exact Or.inr (cell_523 H)
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, rhoS Y]).det = Y 5 0 * FF Y 4 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p50 H.f4
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, rhoS Y]).det = Y 5 0 * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p50 H.d5
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, rhoS Y]).det = DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact H.d5
  · exact Or.inr (cell_261 H)
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, rhoS Y]).det = Y 3 0 * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p30 H.d5
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, rhoS Y]).det = Y 4 0 * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p40 H.d5
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, rhoS Y]).det = Y 5 0 * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p50 H.d5
  · refine Or.inr ⟨?_, ?_⟩
    · have h : s * (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, rhoS Y]).det = (1 * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
      rw [hE04v6_0] at h
      exact (mul_eq_zero.mp h).resolve_left H.hs.ne'
    · exact hdir640
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 4 - Y 6, Y 1 - Y 6, rhoS Y]).det = Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)) := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact hE46v1
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 4 - Y 6, Y 2 - Y 6, rhoS Y]).det = Y 4 0 * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p40 H.d5
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 4 - Y 6, Y 3 - Y 6, rhoS Y]).det = (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact hE46v3
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 4 - Y 6, Y 5 - Y 6, rhoS Y]).det = (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact hE46v5
  · refine Or.inl ?_
    have h : s * (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, rhoS Y]).det = (1 - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1) := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact hE04v1)
  · refine Or.inl ?_
    have h : s * (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, rhoS Y]).det = (1 * Y 5 0 - Y 3 0) * FF Y 0 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact mul_pos (sub_pos.mpr htdp) H.f0)
  · refine Or.inl ?_
    have h : s * (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, rhoS Y]).det = 1 * (Y 5 0 - Y 3 0) * FF Y 0 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact mul_pos (mul_pos one_pos (sub_pos.mpr hdp)) H.f0)
  · refine Or.inl ?_
    have h : s * (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, rhoS Y]).det = (Y 5 0 - Y 3 0) * FF Y 0 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact mul_pos (sub_pos.mpr hdp) H.f0)
  · refine Or.inr ⟨?_, ?_⟩
    · have h : s * (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rhoS Y]).det = (1 * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
      rw [hE04v6_0] at h
      exact (mul_eq_zero.mp h).resolve_left H.hs.ne'
    · exact hdir406

/-! ## Stratum (iii): `p = d` (`Y 3 0 = Y 5 0`), closed by `d = ![1, 0, 0]` -/

theorem rho_closure_pd {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hd1 : 1 < Y 5 0) (hpd : Y 3 0 = Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yS Y)) ∧
      rhoS Y ∈ closure (cellSet (Finset.univ.image Y) (yS Y)) := by
  have e := e3 H
  have ha1 : 0 < Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2 := by
    have h : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det = Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1]; ring
    linarith [H.a1]
  have hrf : 0 < Y 3 2 - Y 5 2 := by
    have h : FF Y 1 = Y 5 0 * (Y 3 2 - Y 5 2) := by
      have hid : FF Y 1 = Y 5 0 * (Y 3 2 - Y 5 2) + (Y 5 0 - Y 3 0) * Y 5 2 := by
        simp only [FF, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY2]; ring
      rw [hid, hpd, sub_self, zero_mul, add_zero]
    have hmul : 0 < Y 5 0 * (Y 3 2 - Y 5 2) := h ▸ H.f1
    exact (mul_pos_iff_of_pos_left H.p50).mp hmul
  have hmid : 0 < s * (Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2) + (Y 5 0 - 1) * (Y 3 2 - Y 5 2) :=
    add_pos (mul_pos H.hs ha1) (mul_pos (sub_pos.mpr hd1) hrf)
  have hY40 : Y 4 0 = 1 + (1 - t) * (Y 5 0 - 1) / s := by
    field_simp [H.hs.ne']; linarith [e.1, hpd]
  let d0 : Fin 3 → ℝ :=
    ![2 * Y 5 0 * (Y 5 0 - 1) * (Y 3 2 - Y 5 2),
      Y 5 0 * s * (Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2) -
        (Y 5 0 - 1) * (Y 4 1 * s * Y 5 2 - Y 4 2 * s * Y 5 1 + s * Y 4 2 + t * Y 5 2 - Y 5 2),
      0]
  refine mem_closure_cellSet_dir (d := d0) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc5 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
    try (rw [show yS Y (0 + 1) = Y 5 from rfl])
    try (rw [show yS Y (1 + 1) = Y 2 from rfl])
    try (rw [show yS Y (2 + 1) = Y 6 from rfl])
    try (rw [show yS Y (3 + 1) = Y 4 from rfl])
    try (rw [show yS Y (4 + 1) = Y 0 from rfl])
    try (rw [show yS Y 0 = Y 0 from rfl])
    try (rw [show yS Y 1 = Y 5 from rfl])
    try (rw [show yS Y 2 = Y 2 from rfl])
    try (rw [show yS Y 3 = Y 6 from rfl])
    try (rw [show yS Y 4 = Y 4 from rfl])
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, rhoS Y]).det = Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact hE50v1
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, rhoS Y]).det = Y 5 0 * FF Y 0 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p50 H.f0
  · refine Or.inr ⟨?_, ?_⟩
    · have h : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, rhoS Y]).det = (Y 5 0 - Y 3 0) * FF Y 0 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
      rw [h, hpd, sub_self, zero_mul]
    · have h : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, d0]).det =
          (Y 5 0 - 1) * (Y 3 2 - Y 5 2) * (s * (Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2) + (Y 5 0 - 1) * (Y 3 2 - Y 5 2)) := by
        simp only [d0, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, hpd, e.2.1, e.2.2]; ring
      rw [h]; exact mul_pos (mul_pos (sub_pos.mpr hd1) hrf) hmid
  · refine Or.inr ⟨?_, ?_⟩
    · have h : s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rhoS Y]).det = (Y 5 0 - Y 3 0) * FF Y 0 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
      rw [hpd, sub_self, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left H.hs.ne'
    · have h : s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, d0]).det =
          (Y 5 0 - 1) * (Y 3 2 - Y 5 2) * (s * (Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2) + (Y 5 0 - 1) * (Y 3 2 - Y 5 2)) := by
        simp only [d0, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, hY40, e.2.1, e.2.2]; field_simp [H.hs.ne']; ring
      exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact mul_pos (mul_pos (sub_pos.mpr hd1) hrf) hmid)
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, rhoS Y]).det = Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact hE50v6
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 2 - Y 5, Y 0 - Y 5, rhoS Y]).det = Y 5 0 * FF Y 0 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p50 H.f0
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, rhoS Y]).det = Y 5 0 * FF Y 1 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p50 H.f1
  · refine Or.inr ⟨?_, ?_⟩
    · simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    · have h : (Matrix.of ![Y 2 - Y 5, Y 3 - Y 5, d0]).det =
          Y 5 0 * (Y 3 2 - Y 5 2) * (s * (Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2) + (Y 5 0 - 1) * (Y 3 2 - Y 5 2)) := by
        simp only [d0, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY2, hpd, e.2.1, e.2.2]; ring
      rw [h]; exact mul_pos (mul_pos H.p50 hrf) hmid
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, rhoS Y]).det = Y 5 0 * FF Y 4 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p50 H.f4
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, rhoS Y]).det = Y 5 0 * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p50 H.d5
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, rhoS Y]).det = DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact H.d5
  · refine Or.inr ⟨?_, ?_⟩
    · simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    · have h : (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, d0]).det = 2 * Y 5 0 * (Y 5 0 - 1) * (Y 3 2 - Y 5 2) := by
        simp only [d0, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY2, H.hY6]; ring
      rw [h]; exact mul_pos (mul_pos (mul_pos two_pos H.p50) (sub_pos.mpr hd1)) hrf
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, rhoS Y]).det = Y 3 0 * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p30 H.d5
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, rhoS Y]).det = Y 4 0 * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p40 H.d5
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, rhoS Y]).det = Y 5 0 * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p50 H.d5
  · refine Or.inl ?_
    have h : s * (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, rhoS Y]).det = (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact hE04v6)
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 4 - Y 6, Y 1 - Y 6, rhoS Y]).det = Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)) := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact hE46v1
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 4 - Y 6, Y 2 - Y 6, rhoS Y]).det = Y 4 0 * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact mul_pos H.p40 H.d5
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 4 - Y 6, Y 3 - Y 6, rhoS Y]).det = (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact hE46v3
  · refine Or.inl ?_
    have h : (Matrix.of ![Y 4 - Y 6, Y 5 - Y 6, rhoS Y]).det = (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact hE46v5
  · refine Or.inl ?_
    have h : s * (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, rhoS Y]).det = (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1) := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact hE04v1)
  · refine Or.inl ?_
    have h : s * (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, rhoS Y]).det = (t * Y 5 0 - Y 3 0) * FF Y 0 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact mul_pos (sub_pos.mpr htdp) H.f0)
  · refine Or.inr ⟨?_, ?_⟩
    · have h : s * (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, rhoS Y]).det = t * (Y 5 0 - Y 3 0) * FF Y 0 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
      rw [hpd, sub_self, mul_zero, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left H.hs.ne'
    · have h : s * (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, d0]).det =
          t * (Y 5 0 - 1) * (Y 3 2 - Y 5 2) * (s * (Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2) + (Y 5 0 - 1) * (Y 3 2 - Y 5 2)) := by
        simp only [d0, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, hpd, hY40, e.2.1, e.2.2]; field_simp [H.hs.ne']; ring
      exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact mul_pos (mul_pos (mul_pos H.ht (sub_pos.mpr hd1)) hrf) hmid)
  · refine Or.inr ⟨?_, ?_⟩
    · have h : s * (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, rhoS Y]).det = (Y 5 0 - Y 3 0) * FF Y 0 := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
      rw [hpd, sub_self, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left H.hs.ne'
    · have h : s * (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, d0]).det =
          (Y 5 0 - 1) * (Y 3 2 - Y 5 2) * (s * (Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2) + (Y 5 0 - 1) * (Y 3 2 - Y 5 2)) := by
        simp only [d0, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, hY40, e.2.1, e.2.2]; field_simp [H.hs.ne']; ring
      exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact mul_pos (mul_pos (sub_pos.mpr hd1) hrf) hmid)
  · refine Or.inl ?_
    have h : s * (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rhoS Y]).det = (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y := by simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    change 0 < (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rhoS Y]).det
    exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact hE04v6)

theorem hE04v1_of_gt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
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
    (hnotQ : ¬ Q45HalfHyp F s t) (hnotFC : ¬ FacetCellF F) (ht_gt : 1 < t) :
    0 < (t - 1) * FF (frameY x 1 0 2 6) 0 +
      s * (1 - frameY x 1 0 2 6 4 0) * (FF (frameY x 1 0 2 6) 0 - FF (frameY x 1 0 2 6) 1) := by
  let Y := frameY x 1 0 2 6
  have H : Facts Y s t := facts_of_fac F hs ht hx3
  have hgY : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det = 0 := hg
  have e := e3 H
  have ⟨_, ha1, _⟩ := q45_conseq F hs ht hx3 hd1 hnotS2 hnotQ
  have hac : 0 < Y 4 0 + Y 4 2 - 1 := by
    by_contra hle; push Not at hle
    have ha6_le : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det ≤ 0 := by
      have ha6_id : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det =
          Y 5 1 * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 5 0 + Y 5 2 - 1) := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]; ring
      rw [ha6_id]
      have h1 : Y 5 1 * (Y 4 0 + Y 4 2 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos H.p51.le hle
      have h2 : 0 < Y 4 1 * (Y 5 0 + Y 5 2 - 1) :=
        mul_pos H.p41 (by linarith [H.p50, H.p52, hd1])
      linarith
    linarith [H.a6]
  by_cases hA1 : 0 ≤ Y 4 2 * (Y 5 1 - 1) - Y 4 1 * Y 5 2
  · have hid : (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1) =
        s * ((t - 1) * (Y 4 2 * (Y 5 0 - 1) + (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) +
          s * (1 - Y 4 0) * (Y 4 2 * (Y 5 1 - 1) - Y 4 1 * Y 5 2)) := by
      simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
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
            e.1, e.2.1, e.2.2]; ring
        linarith [hgY]
      have hid : (Y 4 0 + Y 4 2 - 1) * ((t - 1) * FF Y 0 +
          s * (1 - Y 4 0) * (FF Y 0 - FF Y 1)) =
          s * (Y 4 0 + Y 4 2 - 1) * (-Y 3 0) * (Y 4 2 * (Y 5 1 - 1) - Y 4 1 * Y 5 2) +
          s * Y 5 0 * Y 4 1 * (Y 4 2 * (1 + t * (Y 5 0 - 1)) + t * Y 5 2 * (1 - Y 4 0)) +
          s * Y 4 2 * Y 5 0 * ((Y 4 0 + Y 4 2 - 1) * (t * Y 5 1 - 1) -
            Y 4 1 * (1 + t * (Y 5 0 + Y 5 2 - 1))) := by
        simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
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

/-- Combined true-domain seam theorem: discharges `s225` for all `p ≤ d` (both `p < d` at any
`t`, including `t = 1`, and `p = d` for `1 < t`). -/
theorem s225_of_true_seam_all {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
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
    (hdp_le : frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 5 0)
    (hdp_or_t : frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 5 0 ∨ 1 < t)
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
  rcases lt_or_eq_of_le hdp_le with hdp | hpd
  · by_cases ht1 : t = 1
    · subst ht1
      obtain ⟨hq₀, hρ⟩ := rho_closure_t1 H hg hq1 hdp
        (htdp_of_seam F hs ht hx3 hg hd1 hnotS2 hnotQ hnotFC hdp)
        (hE50v1_of_seam H hdp.le) (hE50v6_of_seam H hdp.le)
        (hE04v1_of_dp F hs ht hx3 hg hd1 hnotS2 hnotQ hnotFC hdp)
        (hE46v1_of_seam F hs ht hx3 hg hd1 hq1 hnotS2 hnotQ hnotFC hdp.le)
        (hE46v3_of_seam H hdp.le) (hE46v5_of_seam H hg.le hM0)
      have hσ := sigma_closure H hq₀ hS1 hM0 hM1
      by_contra hlt; push Not at hlt
      exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (yS (frameY x 1 0 2 6))
        (yS_inj H) (Finset.univ.image (frameY x 1 0 2 6)) yS_mem hρ hσ hlt)
    · exact s225_of_true_seam' F hs ht hx3 hg hd1 hq1 hnotS2 hnotQ hnotFC hdp ht1 hS1 hM0 hM1 E hE hnot
  · have ht_gt : 1 < t := by
      rcases hdp_or_t with hlt | hgt
      · exact absurd hpd hlt.ne
      · exact hgt
    have htdp : frameY x 1 0 2 6 3 0 < t * frameY x 1 0 2 6 5 0 := by
      rw [hpd]; exact lt_mul_of_one_lt_left H.p50 ht_gt
    obtain ⟨hq₀, hρ⟩ := rho_closure_pd H hd1 hpd htdp
      (hE50v1_of_seam H hdp_le) (hE50v6_of_seam H hdp_le)
      (hE04v1_of_gt_one F hs ht hx3 hg hd1 hnotS2 hnotQ hnotFC ht_gt)
      (hE04v6_gt_one H hg ht_gt)
      (hE46v1_of_seam F hs ht hx3 hg hd1 hq1 hnotS2 hnotQ hnotFC hdp_le)
      (hE46v3_of_seam H hdp_le) (hE46v5_of_seam H hg.le hM0)
    have hσ := sigma_closure H hq₀ hS1 hM0 hM1
    by_contra hlt; push Not at hlt
    exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (yS (frameY x 1 0 2 6))
      (yS_inj H) (Finset.univ.image (frameY x 1 0 2 6)) yS_mem hρ hσ hlt)

/-! ## Stratum (ii): `K = 0 & t > 1 & p > d` — Obstruction -/

theorem neg_four_cells_pgtd {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hpgtd : Y 5 0 < Y 3 0) :
    (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, rhoS Y]).det < 0 ∧
    (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rhoS Y]).det < 0 ∧
    (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, rhoS Y]).det < 0 ∧
    (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, rhoS Y]).det < 0 := by
  have e := e3 H
  have hneg : (Y 5 0 - Y 3 0) * FF Y 0 < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hpgtd) H.f0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, rhoS Y]).det = (Y 5 0 - Y 3 0) * FF Y 0 := by
      simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    rw [h]; exact hneg
  · have h : s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rhoS Y]).det = (Y 5 0 - Y 3 0) * FF Y 0 := by
      simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    by_contra hge; push Not at hge; linarith [mul_nonneg H.hs.le hge]
  · have h : s * (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, rhoS Y]).det = t * ((Y 5 0 - Y 3 0) * FF Y 0) := by
      simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    have htneg : t * ((Y 5 0 - Y 3 0) * FF Y 0) < 0 := mul_neg_of_pos_of_neg H.ht hneg
    by_contra hge; push Not at hge; linarith [mul_nonneg H.hs.le hge]
  · have h : s * (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, rhoS Y]).det = (Y 5 0 - Y 3 0) * FF Y 0 := by
      simp only [rhoS, dirS, FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2]; ring
    by_contra hge; push Not at hge; linarith [mul_nonneg H.hs.le hge]

/-- Exact rational `p > d` point on `KY = 0 ∧ 1 < t` with `0 < LamD Y` and `0 < Lam_2 Y`
(satisfies `SeamShape`, `¬ Q45HalfHyp`, and `¬ FacetCellF` verified by C++ 9-facet sweep). -/
theorem obstruction_pgtd_lam2_pos :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), SeamShape Y s t ∧
      ¬ ((KY Y < 0 → (s ≤ 1 → 1 < Y 5 0) ∧ (1 < s → Y 4 0 < Y 3 0)) ∧
         (0 < KY Y → (t ≤ 1 → 1 < Y 4 0) ∧ (1 < t → Y 5 0 < Y 3 0)) ∧
         (KY Y = 0 → 1 < Y 4 0 ∧ 1 < Y 5 0)) ∧
      KY Y = 0 ∧ 1 < t ∧ Y 5 0 < Y 3 0 ∧ 0 < LamD Y ∧
      0 < (1 - Y 3 2) * aD Y 2 + Y 3 2 * aD Y 6 := by
  let Y : Fin 7 → Fin 3 → ℝ :=
    ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![13/8, 73/48, 23/32], ![1/4, 1/24, 15/16], ![3/2, 3/4, 1/8], ![0, 0, 1]]
  refine ⟨Y, 1/2, 2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> norm_num [Y]
    all_goals norm_num [Y, Matrix.det_fin_three]
  all_goals norm_num [Y, KY, LamD, aD, Matrix.det_fin_three]

end Minimality.SeamRowC05264V
