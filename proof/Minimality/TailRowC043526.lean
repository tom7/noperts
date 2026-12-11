module

public import Minimality.TailRowsEG

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Minimality.TailRowC043526

open scoped Matrix
open Finset Filter Minimality Minimality.CornerEQ Minimality.TailRowsE
  Minimality.TailRow2346 Minimality.T24.ResidueRows Minimality.RimCell Minimality.TailRowsEG

lemma zc6 : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide

def yC6 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 6 → Fin 3 → ℝ := ![Y 0, Y 4, Y 3, Y 5, Y 2, Y 6]

lemma yC6_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (yC6 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc6 i
  have hj := zc6 j
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [yC6] at hij; exact absurd hij (hne _ _ (by decide)))

lemma yC6_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 6, yC6 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc6 i
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

/-- Direction for `C043526`: `cr3 (nG Y) (rho3 Y) + cr3 (rho3 Y) (nE Y)`,
which is `+dotp (rho3 Y) (rho3 Y)` on both `nG Y` (edges `04`, `60`) and `nE Y` (edges `35`, `52`). -/
def dir3C (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cr3 (nG Y) (rho3 Y) + cr3 (rho3 Y) (nE Y)

private lemma dirlemC (a b r : Fin 3 → ℝ) (hr : r = cr3 a b) :
    dotp a (cr3 b r + cr3 r a) = dotp r r ∧
    dotp b (cr3 b r + cr3 r a) = dotp r r := by
  subst hr
  constructor <;> simp only [cr3, dotp, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

private lemma zdirEC {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (u w : Fin 3 → ℝ)
    (h : cr3 u w = nE Y) : (Matrix.of ![u, w, dir3C Y]).det = dotp (rho3 Y) (rho3 Y) := by
  have hd : (Matrix.of ![u, w, dir3C Y]).det = dotp (cr3 u w) (dir3C Y) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, cr3, dotp]; ring
  rw [hd, h]
  exact (dirlemC (nE Y) (nG Y) (rho3 Y) (rho_eq H)).1

private lemma zdirGC {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (u w : Fin 3 → ℝ)
    (h : cr3 u w = nG Y) : (Matrix.of ![u, w, dir3C Y]).det = dotp (rho3 Y) (rho3 Y) := by
  have hd : (Matrix.of ![u, w, dir3C Y]).det = dotp (cr3 u w) (dir3C Y) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, cr3, dotp]; ring
  rw [hd, h]
  exact (dirlemC (nE Y) (nG Y) (rho3 Y) (rho_eq H)).2

private lemma dotp_posC (r : Fin 3 → ℝ) (h : r 1 ≠ 0) : 0 < dotp r r := by
  unfold dotp; nlinarith [sq_pos_of_ne_zero h, sq_nonneg (r 0), sq_nonneg (r 2)]

set_option hygiene false in
macro "chkC" : tactic => `(tactic| (
  simp only [dA1, dA2, dA6, dB2, dg, dD4, dF, dBk, A4, e0d, rho3, cr3, nE, nG, dir3C, dotp,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    H.hY0, H.hY1, H.hY2, H.hY6, e30, e31, e32]
  ring))

/-- Closure of `rho3 Y` in the 6-cycle cell `C043526 = (0, 4, 3, 5, 2, 6)` for `t ≥ 1`. -/
theorem rho3_closure_c043526 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : 1 ≤ t) (hg : dg Y < 0) (hF06 : dF Y 6 < dF Y 0)
    (hA6b : -dBk Y 2 < dA6 Y)
    (hb32 : dBk Y 3 < dBk Y 2)
    (h26_1 : 0 < (-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6)
    (h43_1 : 0 < (Matrix.of ![Y 3 - Y 4, Y 1 - Y 4, rho3 Y]).det)
    (ht1_dir : t = 1 → ∃ d : Fin 3 → ℝ,
      0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, d]).det ∧
      0 < (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, d]).det ∧
      0 < (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, d]).det ∧
      0 < (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, d]).det ∧
      0 < (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, d]).det ∧
      0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, d]).det ∧
      0 < (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, d]).det ∧
      0 < (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, d]).det ∧
      0 < (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, d]).det ∧
      0 < (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, d]).det ∧
      0 < (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, d]).det ∧
      0 < (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, d]).det) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yC6 Y)) ∧
      rho3 Y ∈ closure (cellSet (Finset.univ.image Y) (yC6 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have ha2 : 0 < dA2 Y := H.a2
  have ha6 : 0 < dA6 Y := H.a6
  have hF0 : 0 < dF Y 0 := H.f0
  have hF1 : 0 < dF Y 1 := H.f1
  have hF6 : 0 < dF Y 6 := H.f6
  have hbk1 : 0 < -dBk Y 1 := neg_pos.mpr H.b1
  have hbk2 : 0 < -dBk Y 2 := neg_pos.mpr H.b2
  have hbk3 : 0 < -dBk Y 3 := neg_pos.mpr H.b3
  have hbk5 : 0 < -dBk Y 5 := neg_pos.mpr H.b5
  have ht1p : 0 ≤ t - 1 := sub_nonneg.mpr ht1
  have hF06p : 0 < dF Y 0 - dF Y 6 := sub_pos.mpr hF06
  have hF46p : 0 < dF Y 4 - dF Y 6 := by
    have h40 : s * dF Y 4 = (s + t - 1) * dF Y 0 := by chkC
    have h04 : dF Y 0 ≤ dF Y 4 := by
      have hs0 : 0 < s := H.hs
      nlinarith [mul_le_mul_of_nonneg_right (by linarith [ht1] : s ≤ s + t - 1) hF0.le]
    linarith [hF06]
  have hb32p : 0 < (-dBk Y 3) - (-dBk Y 2) := sub_pos.mpr (neg_lt_neg hb32)
  have hng : 0 < -dg Y := neg_pos.mpr hg
  have hAm : 0 < dA6 Y - (-dBk Y 2) := sub_pos.mpr hA6b
  have hρ1 : rho3 Y 1 ≠ 0 := by
    have : rho3 Y 1 = Y 4 1 * (dF Y 0 - dF Y 6) := by simp [rho3]
    rw [this]; exact (mul_pos H.p41 hF06p).ne'
  have hdd : 0 < dotp (rho3 Y) (rho3 Y) := dotp_posC _ hρ1
  have hy0 : yC6 Y 0 = Y 0 := rfl
  have hy1 : yC6 Y 1 = Y 4 := rfl
  have hy2 : yC6 Y 2 = Y 3 := rfl
  have hy3 : yC6 Y 3 = Y 5 := rfl
  have hy4 : yC6 Y 4 = Y 2 := rfl
  have hy5 : yC6 Y 5 = Y 6 := rfl
  have hy01 : yC6 Y (0 + 1) = Y 4 := rfl
  have hy11 : yC6 Y (1 + 1) = Y 3 := rfl
  have hy21 : yC6 Y (2 + 1) = Y 5 := rfl
  have hy31 : yC6 Y (3 + 1) = Y 2 := rfl
  have hy41 : yC6 Y (4 + 1) = Y 6 := rfl
  have hy51 : yC6 Y (5 + 1) = Y 0 := rfl
  have ⟨d, hd_046, hd_352, hd_041, hd_042, hd_043, hd_045, hd_430, hd_435,
      hd_350, hd_351, hd_354, hd_356, hd_tgt1⟩ :
      ∃ d : Fin 3 → ℝ,
        (t = 1 → 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, d]).det) ∧
        (t = 1 → 0 < (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, d]).det) ∧
        (t = 1 → 0 < (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, d]).det) ∧
        (t = 1 → 0 < (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, d]).det) ∧
        (t = 1 → 0 < (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, d]).det) ∧
        (t = 1 → 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, d]).det) ∧
        (t = 1 → 0 < (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, d]).det) ∧
        (t = 1 → 0 < (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, d]).det) ∧
        (t = 1 → 0 < (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, d]).det) ∧
        (t = 1 → 0 < (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, d]).det) ∧
        (t = 1 → 0 < (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, d]).det) ∧
        (t = 1 → 0 < (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, d]).det) ∧
        (1 < t → d = dir3C Y) := by
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · obtain ⟨d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := ht1_dir rfl
      exact ⟨d, fun _ => h1, fun _ => h2, fun _ => h3, fun _ => h4, fun _ => h5, fun _ => h6,
        fun _ => h7, fun _ => h8, fun _ => h9, fun _ => h10, fun _ => h11, fun _ => h12,
        fun hlt => absurd hlt (lt_irrefl _)⟩
    · exact ⟨dir3C Y, fun h => absurd h hgt.ne', fun h => absurd h hgt.ne',
        fun h => absurd h hgt.ne', fun h => absurd h hgt.ne', fun h => absurd h hgt.ne',
        fun h => absurd h hgt.ne', fun h => absurd h hgt.ne', fun h => absurd h hgt.ne',
        fun h => absurd h hgt.ne', fun h => absurd h hgt.ne', fun h => absurd h hgt.ne',
        fun h => absurd h hgt.ne', fun _ => rfl⟩
  refine mem_closure_cellSet_dir (d := d) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc6 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (rw [hy0] at hvi; exact absurd rfl hvi)
    try (rw [hy01] at hvi1; exact absurd rfl hvi1)
    try (rw [hy1] at hvi; exact absurd rfl hvi)
    try (rw [hy11] at hvi1; exact absurd rfl hvi1)
    try (rw [hy2] at hvi; exact absurd rfl hvi)
    try (rw [hy21] at hvi1; exact absurd rfl hvi1)
    try (rw [hy3] at hvi; exact absurd rfl hvi)
    try (rw [hy31] at hvi1; exact absurd rfl hvi1)
    try (rw [hy4] at hvi; exact absurd rfl hvi)
    try (rw [hy41] at hvi1; exact absurd rfl hvi1)
    try (rw [hy5] at hvi; exact absurd rfl hvi)
    try (rw [hy51] at hvi1; exact absurd rfl hvi1)
  all_goals
    try rw [hy0]
    try rw [hy01]
    try rw [hy1]
    try rw [hy11]
    try rw [hy2]
    try rw [hy21]
    try rw [hy3]
    try rw [hy31]
    try rw [hy4]
    try rw [hy41]
    try rw [hy5]
    try rw [hy51]
  · -- E04 v1
    have h : (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, rho3 Y]).det =
        Y 4 1 * (t - 1) * dA2 Y := by chkC
    rw [h]
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Or.inr ⟨by ring, hd_041 rfl⟩
    · exact Or.inl (mul_pos (mul_pos H.p41 (sub_pos.mpr hgt)) ha2)
  · -- E04 v2
    have h : (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, rho3 Y]).det =
        (t - 1) * (-dBk Y 2) * dA2 Y := by chkC
    rw [h]
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Or.inr ⟨by ring, hd_042 rfl⟩
    · exact Or.inl (mul_pos (mul_pos (sub_pos.mpr hgt) hbk2) ha2)
  · -- E04 v3
    have h : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, rho3 Y]).det =
        t * (t - 1) * dA6 Y * dA2 Y := by chkC
    rw [h]
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Or.inr ⟨by ring, hd_043 rfl⟩
    · exact Or.inl (mul_pos (mul_pos (mul_pos H.ht (sub_pos.mpr hgt)) ha6) ha2)
  · -- E04 v5
    have h : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, rho3 Y]).det =
        (t - 1) * dA6 Y * dA2 Y := by chkC
    rw [h]
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Or.inr ⟨by ring, hd_045 rfl⟩
    · exact Or.inl (mul_pos (mul_pos (sub_pos.mpr hgt) ha6) ha2)
  · -- E04 v6 (zero, plane G)
    have h0 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, rho3 Y]).det = 0 := by chkC
    rw [h0]
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Or.inr ⟨rfl, hd_046 rfl⟩
    · refine Or.inr ⟨rfl, ?_⟩
      rw [hd_tgt1 hgt, zdirGC H (Y 4 - Y 0) (Y 6 - Y 0) (by funext k; fin_cases k <;> dsimp [cr3, nG])]
      exact hdd
  · -- E43 v0
    have h : (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, rho3 Y]).det =
        t * (t - 1) * dA6 Y * dA2 Y := by chkC
    rw [h]
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Or.inr ⟨by ring, hd_430 rfl⟩
    · exact Or.inl (mul_pos (mul_pos (mul_pos H.ht (sub_pos.mpr hgt)) ha6) ha2)
  · -- E43 v1
    exact Or.inl h43_1
  · -- E43 v2
    have h : (Matrix.of ![Y 3 - Y 4, Y 2 - Y 4, rho3 Y]).det =
        (s + t - 1) * dA2 Y * (-dg Y) := by chkC
    rw [h]
    exact Or.inl (mul_pos (mul_pos H.hst ha2) hng)
  · -- E43 v5
    have h : (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, rho3 Y]).det =
        (t - 1) * (s + t - 1) * dA6 Y * dA2 Y := by chkC
    rw [h]
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Or.inr ⟨by ring, hd_435 rfl⟩
    · exact Or.inl (mul_pos (mul_pos (mul_pos (sub_pos.mpr hgt) H.hst) ha6) ha2)
  · -- E43 v6
    have h : (Matrix.of ![Y 3 - Y 4, Y 6 - Y 4, rho3 Y]).det =
        t * dA6 Y * (dF Y 4 - dF Y 6) := by chkC
    rw [h]
    exact Or.inl (mul_pos (mul_pos H.ht ha6) hF46p)
  · -- E35 v0
    have h : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, rho3 Y]).det =
        s * (t - 1) * dA6 Y * dA2 Y := by chkC
    rw [h]
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Or.inr ⟨by ring, hd_350 rfl⟩
    · exact Or.inl (mul_pos (mul_pos (mul_pos H.hs (sub_pos.mpr hgt)) ha6) ha2)
  · -- E35 v1
    have h : (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, rho3 Y]).det =
        (t - 1) * dF Y 1 * dA6 Y := by chkC
    rw [h]
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Or.inr ⟨by ring, hd_351 rfl⟩
    · exact Or.inl (mul_pos (mul_pos (sub_pos.mpr hgt) hF1) ha6)
  · -- E35 v2 (zero, plane -E)
    have h0 : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, rho3 Y]).det = 0 := by chkC
    rw [h0]
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Or.inr ⟨rfl, hd_352 rfl⟩
    · refine Or.inr ⟨rfl, ?_⟩
      rw [hd_tgt1 hgt, zdirEC H (Y 5 - Y 3) (Y 2 - Y 3) (by funext k; fin_cases k <;> dsimp [cr3, nE] <;> ring)]
      exact hdd
  · -- E35 v4
    have h : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, rho3 Y]).det =
        (t - 1) * (s + t - 1) * dA6 Y * dA2 Y := by chkC
    rw [h]
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Or.inr ⟨by ring, hd_354 rfl⟩
    · exact Or.inl (mul_pos (mul_pos (mul_pos (sub_pos.mpr hgt) H.hst) ha6) ha2)
  · -- E35 v6
    have h : (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, rho3 Y]).det =
        (t - 1) * dA6 Y * dF Y 6 := by chkC
    rw [h]
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Or.inr ⟨by ring, hd_356 rfl⟩
    · exact Or.inl (mul_pos (mul_pos (sub_pos.mpr hgt) ha6) hF6)
  · -- E52 v0
    have h : (Matrix.of ![Y 2 - Y 5, Y 0 - Y 5, rho3 Y]).det =
        s * dA2 Y * (dA6 Y - (-dBk Y 2)) := by chkC
    rw [h]
    exact Or.inl (mul_pos (mul_pos H.hs ha2) hAm)
  · -- E52 v1
    have h : (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, rho3 Y]).det =
        dF Y 1 * (dA6 Y - (-dBk Y 2)) := by chkC
    rw [h]
    exact Or.inl (mul_pos hF1 hAm)
  · -- E52 v3 (zero, plane -E)
    have h0 : (Matrix.of ![Y 2 - Y 5, Y 3 - Y 5, rho3 Y]).det = 0 := by chkC
    rw [h0]
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · refine Or.inr ⟨rfl, ?_⟩
      have heq : (Matrix.of ![Y 2 - Y 5, Y 3 - Y 5, d]).det =
          (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, d]).det := by
        simp [Matrix.det_fin_three]; ring
      rw [heq]
      exact hd_352 rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rw [hd_tgt1 hgt, zdirEC H (Y 2 - Y 5) (Y 3 - Y 5) (by funext k; fin_cases k <;> dsimp [cr3, nE] <;> ring)]
      exact hdd
  · -- E52 v4
    have h : (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, rho3 Y]).det =
        (s + t - 1) * dA2 Y * (dA6 Y - (-dBk Y 2)) := by chkC
    rw [h]
    exact Or.inl (mul_pos (mul_pos H.hst ha2) hAm)
  · -- E52 v6
    have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, rho3 Y]).det =
        dF Y 6 * (dA6 Y - (-dBk Y 2)) := by chkC
    rw [h]
    exact Or.inl (mul_pos hF6 hAm)
  · -- E26 v0
    have h : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, rho3 Y]).det =
        (-dBk Y 2) * (dF Y 0 - dF Y 6) := by chkC
    rw [h]
    exact Or.inl (mul_pos hbk2 hF06p)
  · -- E26 v1
    have h : (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, rho3 Y]).det =
        (-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6 := by chkC
    rw [h]
    exact Or.inl h26_1
  · -- E26 v3
    have h : (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, rho3 Y]).det =
        ((-dBk Y 3) - (-dBk Y 2)) * dF Y 6 := by chkC
    rw [h]
    exact Or.inl (mul_pos hb32p hF6)
  · -- E26 v4
    have h : (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, rho3 Y]).det =
        (-dBk Y 2) * (dF Y 4 - dF Y 6) := by chkC
    rw [h]
    exact Or.inl (mul_pos hbk2 hF46p)
  · -- E26 v5
    have h : (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, rho3 Y]).det =
        (dA6 Y - (-dBk Y 2)) * dF Y 6 := by chkC
    rw [h]
    exact Or.inl (mul_pos hAm hF6)
  · -- E60 v1
    have h : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, rho3 Y]).det =
        Y 4 1 * (dF Y 0 - dF Y 6) := by chkC
    rw [h]
    exact Or.inl (mul_pos H.p41 hF06p)
  · -- E60 v2
    have h : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, rho3 Y]).det =
        (-dBk Y 2) * (dF Y 0 - dF Y 6) := by chkC
    rw [h]
    exact Or.inl (mul_pos hbk2 hF06p)
  · -- E60 v3
    have h : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, rho3 Y]).det =
        t * dA6 Y * (dF Y 0 - dF Y 6) := by chkC
    rw [h]
    exact Or.inl (mul_pos (mul_pos H.ht ha6) hF06p)
  · -- E60 v4 (zero, plane G)
    have h0 : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, rho3 Y]).det = 0 := by chkC
    rw [h0]
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · refine Or.inr ⟨rfl, ?_⟩
      have heq : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, d]).det =
          (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, d]).det := by
        simp [Matrix.det_fin_three]; ring
      rw [heq]
      exact hd_046 rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rw [hd_tgt1 hgt, zdirGC H (Y 0 - Y 6) (Y 4 - Y 6) (by funext k; fin_cases k <;> dsimp [cr3, nG] <;> ring)]
      exact hdd
  · -- E60 v5
    have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, rho3 Y]).det =
        dA6 Y * (dF Y 0 - dF Y 6) := by chkC
    rw [h]
    exact Or.inl (mul_pos ha6 hF06p)

/-- Tail conv-pair row on the 6-cycle `C043526 = (0, 4, 3, 5, 2, 6)` for `t ≥ 1`,
`ρ = rho3 Y`, `σ = x6 - x0`: `0 ≤ ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ rho3 Y` under `¬ IsRupert`. -/
theorem c043526_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : 1 ≤ t) (hg : dg Y < 0) (hF06 : dF Y 6 < dF Y 0)
    (hA6b : -dBk Y 2 < dA6 Y)
    (hb32 : dBk Y 3 < dBk Y 2)
    (h26_1 : 0 < (-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6)
    (h43_1 : 0 < (Matrix.of ![Y 3 - Y 4, Y 1 - Y 4, rho3 Y]).det)
    (ht1_dir : t = 1 → ∃ d : Fin 3 → ℝ,
      0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, d]).det ∧
      0 < (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, d]).det ∧
      0 < (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, d]).det ∧
      0 < (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, d]).det ∧
      0 < (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, d]).det ∧
      0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, d]).det ∧
      0 < (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, d]).det ∧
      0 < (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, d]).det ∧
      0 < (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, d]).det ∧
      0 < (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, d]).det ∧
      0 < (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, d]).det ∧
      0 < (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, d]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ rho3 Y := by
  obtain ⟨⟨q₀, hq₀⟩, hρ⟩ := rho3_closure_c043526 H ht1 hg hF06 hA6b hb32 h26_1 h43_1 ht1_dir
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hσ : (Y 6 - Y 0) ∈ closure (convSet (yC6 Y)) := by
    refine Minimality.CornerEQ.mem_closure_convSet
      (cellSet_subset_convSet (by norm_num) (yC6_inj H) yC6_mem hq₀) fun i => ?_
    have hi := zc6 i
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · have e0 : yC6 Y (0 + 1) = Y 4 := rfl
      have e1 : yC6 Y (0 + 2) = Y 3 := rfl
      have e2 : yC6 Y 0 = Y 0 := rfl
      have h : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 6 - Y 0]).det = t * dA6 Y := by chkC
      dsimp [omega]; rw [e0, e1, e2, h]; exact (mul_pos H.ht H.a6).le
    · have e0 : yC6 Y (1 + 1) = Y 3 := rfl
      have e1 : yC6 Y (1 + 2) = Y 5 := rfl
      have e2 : yC6 Y 1 = Y 4 := rfl
      have h : (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, Y 6 - Y 0]).det = (s + t - 1) * dA6 Y := by chkC
      dsimp [omega]; rw [e0, e1, e2, h]; exact (mul_pos H.hst H.a6).le
    · have e0 : yC6 Y (2 + 1) = Y 5 := rfl
      have e1 : yC6 Y (2 + 2) = Y 2 := rfl
      have e2 : yC6 Y 2 = Y 3 := rfl
      have h : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, Y 6 - Y 0]).det = dF Y 0 - dF Y 6 := by chkC
      dsimp [omega]; rw [e0, e1, e2, h]; exact (sub_pos.mpr hF06).le
    · have e0 : yC6 Y (3 + 1) = Y 2 := rfl
      have e1 : yC6 Y (3 + 2) = Y 6 := rfl
      have e2 : yC6 Y 3 = Y 5 := rfl
      have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, Y 6 - Y 0]).det =
          -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by chkC
      dsimp [omega]; rw [e0, e1, e2, h]; exact (neg_pos.mpr H.c6).le
    · have e0 : yC6 Y (4 + 1) = Y 6 := rfl
      have e1 : yC6 Y (4 + 2) = Y 0 := rfl
      have e2 : yC6 Y 4 = Y 2 := rfl
      have h : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, Y 6 - Y 0]).det = 0 := by chkC
      dsimp [omega]; rw [e0, e1, e2, h]
    · have e0 : yC6 Y (5 + 1) = Y 0 := rfl
      have e1 : yC6 Y (5 + 2) = Y 4 := rfl
      have e2 : yC6 Y 5 = Y 6 := rfl
      have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, Y 6 - Y 0]).det = 0 := by chkC
      dsimp [omega]; rw [e0, e1, e2, h]
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 6) E hE _
    (yC6_inj H) (Finset.univ.image Y) yC6_mem hρ hσ hlt)

/-! ## Exact satisfiability checks at `t = 1` and `t > 1` -/

/-- Exact `t = 1` witness: `s = 9/4, t = 1, Y 4 = (3, 5/2, 2), Y 5 = (3/2, 11/4, 5/4)`. -/
noncomputable def Y_t1 : Fin 7 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![6, 67 / 8, 23 / 4]
  | 4 => ![3, 5 / 2, 2]
  | 5 => ![3 / 2, 11 / 4, 5 / 4]
  | 6 => ![0, 0, 1]

lemma facts_t1 : Facts Y_t1 (9 / 4) 1 where
  hY0 := rfl
  hY1 := rfl
  hY2 := rfl
  hY6 := rfl
  hx3 := by ext i; fin_cases i <;> simp [Y_t1] <;> norm_num
  hs := by norm_num
  ht := by norm_num
  hst := by norm_num
  p30 := by simp [Y_t1]
  p31 := by simp [Y_t1]
  p32 := by simp [Y_t1]
  p40 := by simp [Y_t1]
  p41 := by simp [Y_t1]
  p42 := by simp [Y_t1]
  p50 := by simp [Y_t1]
  p51 := by simp [Y_t1]
  p52 := by simp [Y_t1]
  a1 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  a2 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  a6 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  b1 := by simp [Y_t1, Matrix.det_fin_three]
  b2 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  b3 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  b5 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  c1 := by simp [Y_t1, Matrix.det_fin_three]
  c3 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  c4 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  c6 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  d0 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  d1 := by simp [Y_t1, Matrix.det_fin_three]
  d4 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  d5 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  e0 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  e1 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  e2 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  e5 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  f0 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  f1 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  f4 := by simp [Y_t1, Matrix.det_fin_three]; norm_num
  f6 := by simp [Y_t1, Matrix.det_fin_three]; norm_num

theorem Y_t1_hyps :
    (1 : ℝ) ≤ 1 ∧ dg Y_t1 < 0 ∧ dF Y_t1 6 < dF Y_t1 0 ∧ -dBk Y_t1 2 < dA6 Y_t1 ∧
    dBk Y_t1 3 < dBk Y_t1 2 ∧
    0 < (-dBk Y_t1 2) * dF Y_t1 1 - A4 Y_t1 * dF Y_t1 6 ∧
    0 < (Matrix.of ![Y_t1 3 - Y_t1 4, Y_t1 1 - Y_t1 4, rho3 Y_t1]).det ∧
    (∃ d : Fin 3 → ℝ,
      0 < (Matrix.of ![Y_t1 4 - Y_t1 0, Y_t1 6 - Y_t1 0, d]).det ∧
      0 < (Matrix.of ![Y_t1 5 - Y_t1 3, Y_t1 2 - Y_t1 3, d]).det ∧
      0 < (Matrix.of ![Y_t1 4 - Y_t1 0, Y_t1 1 - Y_t1 0, d]).det ∧
      0 < (Matrix.of ![Y_t1 4 - Y_t1 0, Y_t1 2 - Y_t1 0, d]).det ∧
      0 < (Matrix.of ![Y_t1 4 - Y_t1 0, Y_t1 3 - Y_t1 0, d]).det ∧
      0 < (Matrix.of ![Y_t1 4 - Y_t1 0, Y_t1 5 - Y_t1 0, d]).det ∧
      0 < (Matrix.of ![Y_t1 3 - Y_t1 4, Y_t1 0 - Y_t1 4, d]).det ∧
      0 < (Matrix.of ![Y_t1 3 - Y_t1 4, Y_t1 5 - Y_t1 4, d]).det ∧
      0 < (Matrix.of ![Y_t1 5 - Y_t1 3, Y_t1 0 - Y_t1 3, d]).det ∧
      0 < (Matrix.of ![Y_t1 5 - Y_t1 3, Y_t1 1 - Y_t1 3, d]).det ∧
      0 < (Matrix.of ![Y_t1 5 - Y_t1 3, Y_t1 4 - Y_t1 3, d]).det ∧
      0 < (Matrix.of ![Y_t1 5 - Y_t1 3, Y_t1 6 - Y_t1 3, d]).det) := by
  refine ⟨le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ![76, 100, 85], ?_⟩ <;>
  · simp [Y_t1, dg, dF, dBk, dA6, A4, rho3, Matrix.det_fin_three]
    norm_num

/-- Exact `t > 1` witness: `s = 2, t = 3/2, Y 4 = (2, 1/2, 2), Y 5 = (2, 9/4, 1/2)`. -/
noncomputable def Y_tgt1 : Fin 7 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![9 / 2, 35 / 8, 19 / 4]
  | 4 => ![2, 1 / 2, 2]
  | 5 => ![2, 9 / 4, 1 / 2]
  | 6 => ![0, 0, 1]

lemma facts_tgt1 : Facts Y_tgt1 2 (3 / 2) where
  hY0 := rfl
  hY1 := rfl
  hY2 := rfl
  hY6 := rfl
  hx3 := by ext i; fin_cases i <;> simp [Y_tgt1] <;> norm_num
  hs := by norm_num
  ht := by norm_num
  hst := by norm_num
  p30 := by simp [Y_tgt1]
  p31 := by simp [Y_tgt1]
  p32 := by simp [Y_tgt1]
  p40 := by simp [Y_tgt1]
  p41 := by simp [Y_tgt1]
  p42 := by simp [Y_tgt1]
  p50 := by simp [Y_tgt1]
  p51 := by simp [Y_tgt1]
  p52 := by simp [Y_tgt1]
  a1 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  a2 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  a6 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  b1 := by simp [Y_tgt1, Matrix.det_fin_three]
  b2 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  b3 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  b5 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  c1 := by simp [Y_tgt1, Matrix.det_fin_three]
  c3 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  c4 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  c6 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  d0 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  d1 := by simp [Y_tgt1, Matrix.det_fin_three]
  d4 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  d5 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  e0 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  e1 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  e2 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  e5 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  f0 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  f1 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  f4 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num
  f6 := by simp [Y_tgt1, Matrix.det_fin_three]; norm_num

theorem Y_tgt1_hyps :
    (1 : ℝ) ≤ 3 / 2 ∧ dg Y_tgt1 < 0 ∧ dF Y_tgt1 6 < dF Y_tgt1 0 ∧ -dBk Y_tgt1 2 < dA6 Y_tgt1 ∧
    dBk Y_tgt1 3 < dBk Y_tgt1 2 ∧
    0 < (-dBk Y_tgt1 2) * dF Y_tgt1 1 - A4 Y_tgt1 * dF Y_tgt1 6 ∧
    0 < (Matrix.of ![Y_tgt1 3 - Y_tgt1 4, Y_tgt1 1 - Y_tgt1 4, rho3 Y_tgt1]).det := by
  simp [Y_tgt1, dg, dF, dBk, dA6, A4, rho3, Matrix.det_fin_three]
  norm_num

end Minimality.TailRowC043526
