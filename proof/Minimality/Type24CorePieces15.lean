module

public import Minimality.Type24CorePieces14

/-!
# Type 24 Core Pieces 15 (Task GY)

`P.t7_32_36` when the `(2, 6)` level chord `l_star` leaves the open window `(l_lo, l_hi)`,
and the secondary apex systems `(0, 3, -1)`, `(0, 3, +1)`, `(3, 1, -1)` on `cellP`:

- **GY1 (Endpoint window lemmas when `l_star` leaves `(l_lo, l_hi)`):**
  - `not_wallE_P_t7_of_right_end`: if `(l_lo, l_hi)` is a non-empty subwindow of `(l_4, l_K)`
    and at `l_hi` we have `z_2 ≤ z_6 < min(z_0, z_4, z_5)` and `0 < Q2P x (pt7W x l_hi)`,
    then `(3, 2, -1)` holds slightly to the left of `l_hi` inside `(l_lo, l_hi)`, closing
    `WallE_cellP_t7_32_36 x F`.
  - `not_wallE_P_t7_of_left_end`: symmetric left-end lemma at `l_lo` via `(1, 3, +1)`.
- **GY2 (Secondary apex systems `(0, 3, -1)`, `(0, 3, +1)`, `(3, 1, -1)` on `cellP`):**
  - `dForm_P_0_3_neg_iff` / `dForm_P_0_3_neg`, `hForm_P_0_3_iff`, `not_wallE_P_t7_of_0_3_neg_E1`.
  - `dForm_P_0_3_pos_iff` / `dForm_P_0_3_pos`, `not_wallE_P_t7_of_0_3_pos_E1`.
  - `dForm_P_3_1_neg_iff` / `dForm_P_3_1_neg`, `hForm_P_3_1_iff`, `not_wallE_P_t7_of_3_1_neg_E1`.
- **GY3 (Unified `(2, 6)` crown theorem without the "chord inside window" assumption):**
  - `not_wallE_P_t7_of_crown26`: for any non-empty window `(l_lo, l_hi)` and `(2, 6)` level
    chord `l_star`, evaluating `z_2, z_6 < min(z_0, z_4, z_5)` and `0 < Q2P` at the clamped
    point `l_c := max l_lo (min l_hi l_star)` closes `WallE_cellP_t7_32_36 x F` by case split
    on where `l_star` lies relative to `(l_lo, l_hi)`.
- Joint rational satisfiability examples for `not_wallE_P_t7_of_right_end` and `(0, 3, -1)` at `E1`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

private lemma continuous_pt7W15 (x : Fin 7 → ℝ³) : Continuous (pt7W x) := by
  unfold pt7W
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

private lemma x2_ne_x6 (F : S0xFac 9 s0x_S24 x) : x 2 ≠ x 6 := fun h => by
  have h02 := F.zero 0 2 (by decide)
  have h06 := F.neg 0 6 (by decide)
  rw [← h, h02] at h06
  exact lt_irrefl 0 h06

/-! ## GY1: Right-end and left-end window lemmas -/

/-- **GY1 (Right-end `(3, 2, -1)` lemma):** if `(l_lo, l_hi)` is a non-empty subwindow
of `(l_4, l_K)` and at `l_hi` we have `z_2 ≤ z_6 < min(z_0, z_4, z_5)` and `0 < Q2P x (pt7W x l_hi)`,
then `(3, 2, -1)` holds slightly to the left of `l_hi` inside `(l_lo, l_hi)`, closing
`WallE_cellP_t7_32_36 x F`. -/
theorem not_wallE_P_t7_of_right_end (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {l_lo l_hi : ℝ} (hwin : l_lo < l_hi)
    (hl0 : 0 ≤ l_lo) (hl1 : l_hi ≤ 1)
    (ht1 : 1 - oblX2 x 3 ≤ l_lo) (hl4 : pt7L4 F ≤ l_lo)
    (hlc : l_hi ≤ oblX6 x 3) (hl2 : l_hi ≤ (-F.f 2 (x 3)) / (-F.f 2 (x 6)))
    (h26 : ⟪x 2, pt7W x l_hi⟫ ≤ ⟪x 6, pt7W x l_hi⟫)
    (h60 : ⟪x 6, pt7W x l_hi⟫ < ⟪x 0, pt7W x l_hi⟫)
    (h64 : ⟪x 6, pt7W x l_hi⟫ < ⟪x 4, pt7W x l_hi⟫)
    (h65 : ⟪x 6, pt7W x l_hi⟫ < ⟪x 5, pt7W x l_hi⟫)
    (hQ : 0 < Q2P x (pt7W x l_hi)) :
    ¬ WallE_cellP_t7_32_36 x F := by
  have ev_open : ∀ᶠ l in nhds l_hi,
      l_lo < l ∧
      ⟪x 6, pt7W x l⟫ < ⟪x 0, pt7W x l⟫ ∧
      ⟪x 6, pt7W x l⟫ < ⟪x 4, pt7W x l⟫ ∧
      ⟪x 6, pt7W x l⟫ < ⟪x 5, pt7W x l⟫ ∧
      0 < Q2P x (pt7W x l) := by
    have c0 : Continuous (fun l => ⟪x 0, pt7W x l⟫) := continuous_const.inner (continuous_pt7W15 x)
    have c4 : Continuous (fun l => ⟪x 4, pt7W x l⟫) := continuous_const.inner (continuous_pt7W15 x)
    have c5 : Continuous (fun l => ⟪x 5, pt7W x l⟫) := continuous_const.inner (continuous_pt7W15 x)
    have c6 : Continuous (fun l => ⟪x 6, pt7W x l⟫) := continuous_const.inner (continuous_pt7W15 x)
    have cQ : Continuous (fun l => Q2P x (pt7W x l)) := by
      simp only [Q2P, Split.det3_eq_inner]
      exact continuous_const.mul (continuous_const.inner (continuous_pt7W15 x))
    exact (eventually_gt_nhds hwin).and <|
      (c6.continuousAt.eventually_lt c0.continuousAt h60).and <|
      (c6.continuousAt.eventually_lt c4.continuousAt h64).and <|
      (c6.continuousAt.eventually_lt c5.continuousAt h65).and
      (continuousAt_const.eventually_lt cQ.continuousAt hQ)
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.mp ev_open
  let l := l_hi - δ / 2
  have hl_dist : dist l l_hi < δ := by
    rw [Real.dist_eq, show l - l_hi = -(δ / 2) by simp [l], abs_neg, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hlo_l, h60', h64', h65', hQ'⟩ := hP hl_dist
  have hl_lt : l < l_hi := by simp [l]; linarith
  have hl0' : 0 < l := by linarith
  have hl1' : l < 1 := by linarith
  have ht1' : 1 - oblX2 x 3 < l := by linarith
  have hl4' : pt7L4 F < l := by linarith
  have hlc' : l < oblX6 x 3 := by linarith
  have hl2' : l < (-F.f 2 (x 3)) / (-F.f 2 (x 6)) := by linarith
  have h26' : ⟪x 2, pt7W x l⟫ < ⟪x 6, pt7W x l⟫ := by
    have hm := pt7_depth_26_strictMono (x2_ne_x6 F) hl_lt
    linarith
  have hh := (p7_S2_window F hC hl0' hl1' ht1' hl4' hlc' hl2' hQ').1
  rw [hForm_P_3_2_iff] at hh
  exact not_wallE_P_t7_of_3_2_neg F hC hl0' hl1' ht1' hl4' hlc' hl2'
    h26' h60' h64' h65' hh.1 hh.2

/-- **GY1 (Left-end `(1, 3, +1)` lemma):** symmetric to `not_wallE_P_t7_of_right_end`:
if `(l_lo, l_hi)` is a non-empty subwindow of `(l_4, l_K)` and at `l_lo` we have
`z_6 ≤ z_2 < min(z_0, z_4, z_5)` and `0 < Q2P x (pt7W x l_lo)`, then `(1, 3, +1)` holds
slightly to the right of `l_lo` inside `(l_lo, l_hi)`, closing `WallE_cellP_t7_32_36 x F`. -/
theorem not_wallE_P_t7_of_left_end (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {l_lo l_hi : ℝ} (hwin : l_lo < l_hi)
    (hl0 : 0 ≤ l_lo) (hl1 : l_hi ≤ 1)
    (ht1 : 1 - oblX2 x 3 ≤ l_lo) (hl4 : pt7L4 F ≤ l_lo)
    (hlc : l_hi ≤ oblX6 x 3) (hl2 : l_hi ≤ (-F.f 2 (x 3)) / (-F.f 2 (x 6)))
    (h62 : ⟪x 6, pt7W x l_lo⟫ ≤ ⟪x 2, pt7W x l_lo⟫)
    (h20 : ⟪x 2, pt7W x l_lo⟫ < ⟪x 0, pt7W x l_lo⟫)
    (h24 : ⟪x 2, pt7W x l_lo⟫ < ⟪x 4, pt7W x l_lo⟫)
    (h25 : ⟪x 2, pt7W x l_lo⟫ < ⟪x 5, pt7W x l_lo⟫)
    (hQ : 0 < Q2P x (pt7W x l_lo)) :
    ¬ WallE_cellP_t7_32_36 x F := by
  have ev_open : ∀ᶠ l in nhds l_lo,
      l < l_hi ∧
      ⟪x 2, pt7W x l⟫ < ⟪x 0, pt7W x l⟫ ∧
      ⟪x 2, pt7W x l⟫ < ⟪x 4, pt7W x l⟫ ∧
      ⟪x 2, pt7W x l⟫ < ⟪x 5, pt7W x l⟫ ∧
      0 < Q2P x (pt7W x l) := by
    have c0 : Continuous (fun l => ⟪x 0, pt7W x l⟫) := continuous_const.inner (continuous_pt7W15 x)
    have c2 : Continuous (fun l => ⟪x 2, pt7W x l⟫) := continuous_const.inner (continuous_pt7W15 x)
    have c4 : Continuous (fun l => ⟪x 4, pt7W x l⟫) := continuous_const.inner (continuous_pt7W15 x)
    have c5 : Continuous (fun l => ⟪x 5, pt7W x l⟫) := continuous_const.inner (continuous_pt7W15 x)
    have cQ : Continuous (fun l => Q2P x (pt7W x l)) := by
      simp only [Q2P, Split.det3_eq_inner]
      exact continuous_const.mul (continuous_const.inner (continuous_pt7W15 x))
    exact (eventually_lt_nhds hwin).and <|
      (c2.continuousAt.eventually_lt c0.continuousAt h20).and <|
      (c2.continuousAt.eventually_lt c4.continuousAt h24).and <|
      (c2.continuousAt.eventually_lt c5.continuousAt h25).and
      (continuousAt_const.eventually_lt cQ.continuousAt hQ)
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.mp ev_open
  let l := l_lo + δ / 2
  have hl_dist : dist l l_lo < δ := by
    rw [Real.dist_eq, show l - l_lo = δ / 2 by simp [l], abs_of_pos (by linarith)]
    linarith
  obtain ⟨hl_hi, h20', h24', h25', hQ'⟩ := hP hl_dist
  have hl_gt : l_lo < l := by simp [l]; linarith
  have hl0' : 0 < l := by linarith
  have hl1' : l < 1 := by linarith
  have ht1' : 1 - oblX2 x 3 < l := by linarith
  have hl4' : pt7L4 F < l := by linarith
  have hlc' : l < oblX6 x 3 := by linarith
  have hl2' : l < (-F.f 2 (x 3)) / (-F.f 2 (x 6)) := by linarith
  have h62' : ⟪x 6, pt7W x l⟫ < ⟪x 2, pt7W x l⟫ := by
    have hm := pt7_depth_26_strictMono (x2_ne_x6 F) hl_gt
    linarith
  have hh := (p7_S2_window F hC hl0' hl1' ht1' hl4' hlc' hl2' hQ').2
  rw [hForm_P_1_3_iff] at hh
  exact not_wallE_P_t7_of_1_3_pos F hC hl0' hl1' ht1' hl4' hlc' hl2'
    h62' h20' h24' h25' hh.1 hh.2

/-! ## GY2: Secondary apex systems `(0, 3, -1)`, `(0, 3, +1)`, `(3, 1, -1)` -/

/-- **GY2 (`(0, 3, -1)` `dForm` iff):** on `cellP`'s rim `[0, 4, 6, 2, 5]`,
all four `dForm` components of `(0, 3, -1)` are `> 0` iff `max(z_0, z_5) < z_2 < min(z_4, z_6)`. -/
theorem dForm_P_0_3_neg_iff (w : ℝ³) :
    (∀ j : {j : ZMod cellP.k // j ≠ 3},
      0 < ⟪dForm (fun i => x (cellP.r i)) 0 3 (-1) j, w⟫) ↔
      ⟪x 0, w⟫ < ⟪x 2, w⟫ ∧ ⟪x 5, w⟫ < ⟪x 2, w⟫ ∧
        ⟪x 2, w⟫ < ⟪x 4, w⟫ ∧ ⟪x 2, w⟫ < ⟪x 6, w⟫ := by
  rw [dForm_P_iff]
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h4 := h 4 (by decide)
    simp only [
      show ¬ ((0 - 0 - 1 : ZMod cellP.k).val < (3 - 0 - 1 : ZMod cellP.k).val) from by decide,
      show ((1 - 0 - 1 : ZMod cellP.k).val < (3 - 0 - 1 : ZMod cellP.k).val) from by decide,
      show ((2 - 0 - 1 : ZMod cellP.k).val < (3 - 0 - 1 : ZMod cellP.k).val) from by decide,
      show ¬ ((4 - 0 - 1 : ZMod cellP.k).val < (3 - 0 - 1 : ZMod cellP.k).val) from by decide,
      ↓reduceIte] at h0 h1 h2 h4
    dsimp [cellP, rP] at h0 h1 h2 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h02, h52, h24, h26⟩ j hj
    fin_cases j <;> dsimp only <;>
      (split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · change 0 < (-1) * (⟪x 0, w⟫ - ⟪x 2, w⟫); linarith
    · change 0 < (-1) * (⟪x 2, w⟫ - ⟪x 4, w⟫); linarith
    · change 0 < (-1) * (⟪x 2, w⟫ - ⟪x 6, w⟫); linarith
    · exact absurd rfl hj
    · change 0 < (-1) * (⟪x 5, w⟫ - ⟪x 2, w⟫); linarith

/-- **GY2 (`(0, 3, -1)` `dForm`):** sufficient depth order `max(z_0, z_5) < z_2 < min(z_4, z_6)`. -/
lemma dForm_P_0_3_neg (w : ℝ³)
    (h02 : ⟪x 0, w⟫ < ⟪x 2, w⟫) (h52 : ⟪x 5, w⟫ < ⟪x 2, w⟫)
    (h24 : ⟪x 2, w⟫ < ⟪x 4, w⟫) (h26 : ⟪x 2, w⟫ < ⟪x 6, w⟫) :
    ∀ j : {j : ZMod cellP.k // j ≠ 3},
      0 < ⟪dForm (fun i => x (cellP.r i)) 0 3 (-1) j, w⟫ :=
  (dForm_P_0_3_neg_iff w).mpr ⟨h02, h52, h24, h26⟩

/-- **GY2 (`(0, 3)` `hForm` iff):** on `cellP`'s rim `[0, 4, 6, 2, 5]`, both `hForm` components
of `(0, 3)` are `> 0` iff `0 < s * det3 (x 6 - x 2) (x 4 - x 0) w` and
`0 < s * det3 (x 5 - x 2) (x 4 - x 0) w`. -/
theorem hForm_P_0_3_iff (w : ℝ³) :
    (∀ j : {j : ZMod cellP.k // j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 3},
      0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) 0 3 j, w⟫) ↔
      0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 6 - x 2) (x 4 - x 0) w ∧
        0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 5 - x 2) (x 4 - x 0) w := by
  constructor
  · intro h
    have h2 := h ⟨2, by decide⟩
    have h4 := h ⟨4, by decide⟩
    simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner] at h2 h4
    exact ⟨h2, h4⟩
  · rintro ⟨h2, h4⟩ ⟨j, hj⟩
    simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner]
    fin_cases j
    · exact absurd rfl hj.1
    · exact absurd rfl hj.2.1
    · exact h2
    · exact absurd rfl hj.2.2
    · exact h4

/-- **GY2 (`(0, 3, -1)` at `E1 = x 3 - x 6`):** -/
theorem not_wallE_P_t7_of_0_3_neg_E1 (F : S0xFac 9 s0x_S24 x)
    (hc3 : 1 < oblX6 x 3) (hf2 : 0 < ⟪-F.N 2, x 3 - x 6⟫)
    (h02 : ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫) (h52 : ⟪x 5, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫)
    (h24 : ⟪x 2, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫) (h26 : ⟪x 2, x 3 - x 6⟫ < ⟪x 6, x 3 - x 6⟫)
    (hh2 : 0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 6 - x 2) (x 4 - x 0) (x 3 - x 6))
    (hh4 : 0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 5 - x 2) (x 4 - x 0) (x 3 - x 6)) :
    ¬ WallE_cellP_t7_32_36 x F :=
  not_wallE_P_t7_of_apex_E1 F hc3 hf2 (a := 0) (m := 3) (by decide) (by decide) (Or.inr rfl)
    ((hForm_P_0_3_iff (x 3 - x 6)).mpr ⟨hh2, hh4⟩)
    (dForm_P_0_3_neg (x 3 - x 6) h02 h52 h24 h26)

/-- **GY2 (`(0, 3, +1)` `dForm` iff):** on `cellP`'s rim `[0, 4, 6, 2, 5]`,
all four `dForm` components of `(0, 3, +1)` are `> 0` iff `max(z_4, z_6) < z_2 < min(z_0, z_5)`. -/
theorem dForm_P_0_3_pos_iff (w : ℝ³) :
    (∀ j : {j : ZMod cellP.k // j ≠ 3},
      0 < ⟪dForm (fun i => x (cellP.r i)) 0 3 1 j, w⟫) ↔
      ⟪x 4, w⟫ < ⟪x 2, w⟫ ∧ ⟪x 6, w⟫ < ⟪x 2, w⟫ ∧
        ⟪x 2, w⟫ < ⟪x 0, w⟫ ∧ ⟪x 2, w⟫ < ⟪x 5, w⟫ := by
  rw [dForm_P_iff]
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h4 := h 4 (by decide)
    simp only [
      show ¬ ((0 - 0 - 1 : ZMod cellP.k).val < (3 - 0 - 1 : ZMod cellP.k).val) from by decide,
      show ((1 - 0 - 1 : ZMod cellP.k).val < (3 - 0 - 1 : ZMod cellP.k).val) from by decide,
      show ((2 - 0 - 1 : ZMod cellP.k).val < (3 - 0 - 1 : ZMod cellP.k).val) from by decide,
      show ¬ ((4 - 0 - 1 : ZMod cellP.k).val < (3 - 0 - 1 : ZMod cellP.k).val) from by decide,
      ↓reduceIte] at h0 h1 h2 h4
    dsimp [cellP, rP] at h0 h1 h2 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h42, h62, h20, h25⟩ j hj
    fin_cases j <;> dsimp only <;>
      (split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · change 0 < 1 * (⟪x 0, w⟫ - ⟪x 2, w⟫); linarith
    · change 0 < 1 * (⟪x 2, w⟫ - ⟪x 4, w⟫); linarith
    · change 0 < 1 * (⟪x 2, w⟫ - ⟪x 6, w⟫); linarith
    · exact absurd rfl hj
    · change 0 < 1 * (⟪x 5, w⟫ - ⟪x 2, w⟫); linarith

/-- **GY2 (`(0, 3, +1)` at `E1 = x 3 - x 6`):** -/
theorem not_wallE_P_t7_of_0_3_pos_E1 (F : S0xFac 9 s0x_S24 x)
    (hc3 : 1 < oblX6 x 3) (hf2 : 0 < ⟪-F.N 2, x 3 - x 6⟫)
    (h42 : ⟪x 4, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫) (h62 : ⟪x 6, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫)
    (h20 : ⟪x 2, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫) (h25 : ⟪x 2, x 3 - x 6⟫ < ⟪x 5, x 3 - x 6⟫)
    (hh2 : 0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 6 - x 2) (x 4 - x 0) (x 3 - x 6))
    (hh4 : 0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 5 - x 2) (x 4 - x 0) (x 3 - x 6)) :
    ¬ WallE_cellP_t7_32_36 x F :=
  not_wallE_P_t7_of_apex_E1 F hc3 hf2 (a := 0) (m := 3) (by decide) (by decide) (Or.inl rfl)
    ((hForm_P_0_3_iff (x 3 - x 6)).mpr ⟨hh2, hh4⟩)
    ((dForm_P_0_3_pos_iff (x 3 - x 6)).mpr ⟨h42, h62, h20, h25⟩)

/-- **GY2 (`(3, 1, -1)` `dForm` iff):** on `cellP`'s rim `[0, 4, 6, 2, 5]`,
all four `dForm` components of `(3, 1, -1)` are `> 0` iff `max(z_2, z_6) < z_4 < min(z_0, z_5)`. -/
theorem dForm_P_3_1_neg_iff (w : ℝ³) :
    (∀ j : {j : ZMod cellP.k // j ≠ 1},
      0 < ⟪dForm (fun i => x (cellP.r i)) 3 1 (-1) j, w⟫) ↔
      ⟪x 2, w⟫ < ⟪x 4, w⟫ ∧ ⟪x 6, w⟫ < ⟪x 4, w⟫ ∧
        ⟪x 4, w⟫ < ⟪x 0, w⟫ ∧ ⟪x 4, w⟫ < ⟪x 5, w⟫ := by
  rw [dForm_P_iff]
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    simp only [
      show ((0 - 3 - 1 : ZMod cellP.k).val < (1 - 3 - 1 : ZMod cellP.k).val) from by decide,
      show ¬ ((2 - 3 - 1 : ZMod cellP.k).val < (1 - 3 - 1 : ZMod cellP.k).val) from by decide,
      show ¬ ((3 - 3 - 1 : ZMod cellP.k).val < (1 - 3 - 1 : ZMod cellP.k).val) from by decide,
      show ((4 - 3 - 1 : ZMod cellP.k).val < (1 - 3 - 1 : ZMod cellP.k).val) from by decide,
      ↓reduceIte] at h0 h2 h3 h4
    dsimp [cellP, rP] at h0 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h24, h64, h40, h45⟩ j hj
    fin_cases j <;> dsimp only <;>
      (split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · change 0 < (-1) * (⟪x 4, w⟫ - ⟪x 0, w⟫); linarith
    · exact absurd rfl hj
    · change 0 < (-1) * (⟪x 6, w⟫ - ⟪x 4, w⟫); linarith
    · change 0 < (-1) * (⟪x 2, w⟫ - ⟪x 4, w⟫); linarith
    · change 0 < (-1) * (⟪x 4, w⟫ - ⟪x 5, w⟫); linarith

/-- **GY2 (`(3, 1)` `hForm` iff):** on `cellP`'s rim `[0, 4, 6, 2, 5]`, both `hForm` components
of `(3, 1)` are `> 0` iff `0 < s * det3 (x 0 - x 4) (x 5 - x 2) w` and
`0 < s * det3 (x 6 - x 4) (x 5 - x 2) w`. -/
theorem hForm_P_3_1_iff (w : ℝ³) :
    (∀ j : {j : ZMod cellP.k // j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 1},
      0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) 3 1 j, w⟫) ↔
      0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 0 - x 4) (x 5 - x 2) w ∧
        0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 6 - x 4) (x 5 - x 2) w := by
  constructor
  · intro h
    have h0 := h ⟨0, by decide⟩
    have h2 := h ⟨2, by decide⟩
    simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner] at h0 h2
    exact ⟨h0, h2⟩
  · rintro ⟨h0, h2⟩ ⟨j, hj⟩
    simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner]
    fin_cases j
    · exact h0
    · exact absurd rfl hj.2.2
    · exact h2
    · exact absurd rfl hj.1
    · exact absurd rfl hj.2.1

/-- **GY2 (`(3, 1, -1)` at `E1 = x 3 - x 6`):** -/
theorem not_wallE_P_t7_of_3_1_neg_E1 (F : S0xFac 9 s0x_S24 x)
    (hc3 : 1 < oblX6 x 3) (hf2 : 0 < ⟪-F.N 2, x 3 - x 6⟫)
    (h24 : ⟪x 2, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫) (h64 : ⟪x 6, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫)
    (h40 : ⟪x 4, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫) (h45 : ⟪x 4, x 3 - x 6⟫ < ⟪x 5, x 3 - x 6⟫)
    (hh0 : 0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 0 - x 4) (x 5 - x 2) (x 3 - x 6))
    (hh2 : 0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 6 - x 4) (x 5 - x 2) (x 3 - x 6)) :
    ¬ WallE_cellP_t7_32_36 x F :=
  not_wallE_P_t7_of_apex_E1 F hc3 hf2 (a := 3) (m := 1) (by decide) (by decide) (Or.inr rfl)
    ((hForm_P_3_1_iff (x 3 - x 6)).mpr ⟨hh0, hh2⟩)
    ((dForm_P_3_1_neg_iff (x 3 - x 6)).mpr ⟨h24, h64, h40, h45⟩)

/-! ## GY3: Unified `not_wallE_P_t7_of_crown26` -/

/-- **GY3 (Unified `(2, 6)` crown theorem without the "chord inside window" assumption):**
for any non-empty subwindow `(l_lo, l_hi)` of `(l_4, l_K)` and any `(2, 6)` level chord
`l_star` (`z_2 = z_6`), let `l_c := max l_lo (min l_hi l_star)` be `l_star` clamped to
`[l_lo, l_hi]`. If at `pt7W x l_c` we have `z_6 < min(z_0, z_4, z_5)`,
`z_2 < min(z_0, z_4, z_5)`, and `0 < Q2P x (pt7W x l_c)`, then `WallE_cellP_t7_32_36 x F`
fails (via `not_wallE_P_t7_of_right_end`, `not_wallE_P_t7_of_left_end`, or
`not_wallE_P_t7_of_levelChord26`). -/
theorem not_wallE_P_t7_of_crown26 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {l_lo l_hi l_star : ℝ} (hwin : l_lo < l_hi)
    (hl0 : 0 ≤ l_lo) (hl1 : l_hi ≤ 1)
    (ht1 : 1 - oblX2 x 3 ≤ l_lo) (hl4 : pt7L4 F ≤ l_lo)
    (hlc : l_hi ≤ oblX6 x 3) (hl2 : l_hi ≤ (-F.f 2 (x 3)) / (-F.f 2 (x 6)))
    (h26_star : ⟪x 2, pt7W x l_star⟫ = ⟪x 6, pt7W x l_star⟫)
    (h60 : ⟪x 6, pt7W x (max l_lo (min l_hi l_star))⟫ < ⟪x 0, pt7W x (max l_lo (min l_hi l_star))⟫)
    (h64 : ⟪x 6, pt7W x (max l_lo (min l_hi l_star))⟫ < ⟪x 4, pt7W x (max l_lo (min l_hi l_star))⟫)
    (h65 : ⟪x 6, pt7W x (max l_lo (min l_hi l_star))⟫ < ⟪x 5, pt7W x (max l_lo (min l_hi l_star))⟫)
    (h20 : ⟪x 2, pt7W x (max l_lo (min l_hi l_star))⟫ < ⟪x 0, pt7W x (max l_lo (min l_hi l_star))⟫)
    (h24 : ⟪x 2, pt7W x (max l_lo (min l_hi l_star))⟫ < ⟪x 4, pt7W x (max l_lo (min l_hi l_star))⟫)
    (h25 : ⟪x 2, pt7W x (max l_lo (min l_hi l_star))⟫ < ⟪x 5, pt7W x (max l_lo (min l_hi l_star))⟫)
    (hQ : 0 < Q2P x (pt7W x (max l_lo (min l_hi l_star)))) :
    ¬ WallE_cellP_t7_32_36 x F := by
  have hmono := pt7_depth_26_strictMono (x2_ne_x6 F)
  by_cases hhi : l_hi ≤ l_star
  · have hclamp : max l_lo (min l_hi l_star) = l_hi := by
      rw [min_eq_left hhi, max_eq_right hwin.le]
    rw [hclamp] at h60 h64 h65 hQ
    have h26 : ⟪x 2, pt7W x l_hi⟫ ≤ ⟪x 6, pt7W x l_hi⟫ := by
      have hm := hmono.monotone hhi
      linarith
    exact not_wallE_P_t7_of_right_end F hC hwin hl0 hl1 ht1 hl4 hlc hl2 h26 h60 h64 h65 hQ
  · push Not at hhi
    by_cases hlo : l_star ≤ l_lo
    · have hclamp : max l_lo (min l_hi l_star) = l_lo := by
        rw [min_eq_right hhi.le, max_eq_left hlo]
      rw [hclamp] at h20 h24 h25 hQ
      have h62 : ⟪x 6, pt7W x l_lo⟫ ≤ ⟪x 2, pt7W x l_lo⟫ := by
        have hm := hmono.monotone hlo
        linarith
      exact not_wallE_P_t7_of_left_end F hC hwin hl0 hl1 ht1 hl4 hlc hl2 h62 h20 h24 h25 hQ
    · push Not at hlo
      have hclamp : max l_lo (min l_hi l_star) = l_star := by
        rw [min_eq_right hhi.le, max_eq_right hlo.le]
      rw [hclamp] at h60 h64 h65 hQ
      exact not_wallE_P_t7_of_levelChord26 F hC (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) h26_star h60 h64 h65 hQ

/-! ## Joint rational satisfiability examples -/

/-- **GY1 joint rational satisfiability (`not_wallE_P_t7_of_right_end` at `l_hi = 1`):**
satisfies `S0xFac 9 s0x_S24 x`, `CbarIn x`, `H24K.SAT.OB1 x`, `oblX2 x 3 ≤ 1`, non-empty
window `(0, 1)`, `z_2 < z_6 < min(z_0, z_4, z_5)` at `l_hi = 1`, and `0 < Q2P x (pt7W x 1)`. -/
example :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ oblX2 x 3 ≤ 1 ∧
      pt7L4 F ≤ 5/8 ∧ (1 : ℝ) ≤ oblX6 x 3 ∧
      (1 : ℝ) ≤ (-F.f 2 (x 3)) / (-F.f 2 (x 6)) ∧
      ⟪x 2, pt7W x 1⟫ < ⟪x 6, pt7W x 1⟫ ∧
      ⟪x 6, pt7W x 1⟫ < ⟪x 0, pt7W x 1⟫ ∧
      ⟪x 6, pt7W x 1⟫ < ⟪x 4, pt7W x 1⟫ ∧
      ⟪x 6, pt7W x 1⟫ < ⟪x 5, pt7W x 1⟫ ∧
      0 < Q2P x (pt7W x 1) := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 1/2, 0]
  let e6 : ℝ³ := !₂[0, -1/2, 1/4]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/4 : ℝ) • e0 + e2 + (9/4 : ℝ) • e6,
    (3/4 : ℝ) • e0 + (1/4 : ℝ) • e2 + e6,
    (15/16 : ℝ) • e0 + (1/8 : ℝ) • e2 + (1/16 : ℝ) • e6,
    e6]
  let N : Fin 9 → ℝ³ := ![
    !₂[0, 0, -128], !₂[0, -64, -128], !₂[2, 4, 0], !₂[14, 12, 32], !₂[8, -48, -64],
    !₂[-32, 0, 0], !₂[63, 134, 240], !₂[-72, 16, 64], !₂[10, -60, -32]]
  have hw1 : pt7W x 1 = !₂[1/4, -1/8, 5/16] := by
    ext i; fin_cases i <;> simp [pt7W, x, e0, e2, e6] <;> norm_num
  have hx46 : x 4 - x 6 = !₂[3/4, 1/8, 0] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  have hx52 : x 5 - x 2 = !₂[15/16, -15/32, 1/64] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  let v0 : Fin 9 → Fin 7 := ![0, 0, 0, 0, 0, 1, 2, 2, 3]
  have hF_ineq : ∀ F' : S0xFac 9 s0x_S24 x, F'.N = N →
      (∀ t y, F'.f t y = ⟪N t, y - x (v0 t)⟫) → omega4 x = 3 →
      pt7L4 F' ≤ 5/8 ∧ (1 : ℝ) ≤ (-F'.f 2 (x 3)) / (-F'.f 2 (x 6)) := by
    intro F' hFN hFf hom
    constructor
    · rw [pt7L4, hFN]
      have hnum : ⟪N 4, x 3 - x 2⟫ = 20 := by
        simp [N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      have hden : (omega4 x + 1) * (-F'.f 4 (x 1)) = 32 := by
        have hf41 : -F'.f 4 (x 1) = 8 := by
          rw [hFf]; simp [v0, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]
        rw [hom, hf41]; norm_num
      rw [hnum, hden]; norm_num
    · rw [hFf, hFf]
      have hf23 : -⟪N 2, x 3 - x (v0 2)⟫ = 4 := by
        simp [v0, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      have hf26 : -⟪N 2, x 6 - x (v0 2)⟫ = 4 := by
        simp [v0, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      rw [hf23, hf26]; norm_num
  let F : S0xFac 9 s0x_S24 x :=
    { f := fun t y => ⟪N t, y - x (v0 t)⟫
      N := N
      hN := fun t y z => by rw [← inner_sub_right]; congr 1; abel
      zero := by
        intro t i hi
        fin_cases t <;> fin_cases i <;>
          (try (exfalso; revert hi; decide)) <;>
          (simp [v0, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
      neg := by
        intro t i hi
        fin_cases t <;> fin_cases i <;>
          (try (exfalso; revert hi; decide)) <;>
          (simp [v0, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num) }
  refine ⟨x, F, ?_⟩
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hsub3 : x 3 - x 1 = (1/4 : ℝ) • e0 + e2 + (9/4 : ℝ) • e6 := by simp [x]
  have hsub4 : x 4 - x 1 = (3/4 : ℝ) • e0 + (1/4 : ℝ) • e2 + e6 := by simp [x]
  have hsub5 : x 5 - x 1 = (15/16 : ℝ) • e0 + (1/8 : ℝ) • e2 + (1/16 : ℝ) • e6 := by simp [x]
  have h3a : oblX0 x 3 = 1/4 := by simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]
  have h3b : oblX2 x 3 = 1 := by simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]; norm_num
  have h3c : oblX6 x 3 = 9/4 := by simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]; norm_num
  have h4a : oblX0 x 4 = 3/4 := by simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]
  have h4b : oblX2 x 4 = 1/4 := by simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]; norm_num
  have h4c : oblX6 x 4 = 1 := by simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]
  have h5a : oblX0 x 5 = 15/16 := by simp [oblX0, det24, vol3, hsub5, hx0, hx2, hx6, e0, e2, e6]
  have h5b : oblX2 x 5 = 1/8 := by simp [oblX2, det24, vol3, hx0, hsub5, hx2, hx6, e0, e2, e6]; norm_num
  have h5c : oblX6 x 5 = 1/16 := by simp [oblX6, det24, vol3, hx0, hx2, hsub5, hx6, e0, e2, e6]; norm_num
  have hdet24 : det24 x = 1/8 := by simp [det24, vol3, hx0, hx2, hx6, e0, e2, e6]; norm_num
  have hom4 : omega4 x = 3 := by simp [omega4, h4a, h4b, h4c]
  have hFi := hF_ineq F rfl (fun _ _ => rfl) hom4
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, hFi.1, ?_, hFi.2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [omega3, h3a, h3b, h3c]
  · simp [omega4, h4a, h4b, h4c]
  · simp [omega5, h5a, h5b, h5c]; norm_num
  · simp [Delta24, omega3, omega4, omega5, h3a, h3b, h3c, h4a, h4b, h4c, h5a, h5b, h5c]; norm_num
  · simp [hx0, hx2, e0, e2, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [hx0, hx6, e0, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [hx2, hx6, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · rw [h3b]
  · rw [h3c]; norm_num
  · rw [hw1]; simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · rw [hw1]; simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · rw [hw1]; simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · rw [hw1]; simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · rw [Q2P, hdet24, hw1, hx46, hx52]
    simp [Split.det3]; norm_num

/-- **GY2 joint rational satisfiability (`(0, 3, -1)` at `E1 = x 3 - x 6`):**
satisfies `S0xFac 9 s0x_S24 x`, `CbarIn x`, `H24K.SAT.OB1 x`, `oblX2 x 3 ≤ 1`,
`1 < oblX6 x 3`, `0 < ⟪-F.N 2, x 3 - x 6⟫`, `dForm (0, 3, -1)`, and `hForm (0, 3)` at `E1`. -/
example :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ oblX2 x 3 ≤ 1 ∧
      1 < oblX6 x 3 ∧ 0 < ⟪-F.N 2, x 3 - x 6⟫ ∧
      (∀ j : {j : ZMod cellP.k // j ≠ 3},
        0 < ⟪dForm (fun i => x (cellP.r i)) 0 3 (-1) j, x 3 - x 6⟫) ∧
      (∀ j : {j : ZMod cellP.k // j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 3},
        0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) 0 3 j,
          x 3 - x 6⟫) := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[-1/2, 1/2, 0]
  let e6 : ℝ³ := !₂[0, -1, 5/4]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/4 : ℝ) • e0 + e2 + (7/4 : ℝ) • e6,
    (1/4 : ℝ) • e0 + (1/2 : ℝ) • e2 + (3/2 : ℝ) • e6,
    e0 + (1/8 : ℝ) • e2 + (1/16 : ℝ) • e6,
    e6]
  let N : Fin 9 → ℝ³ := ![
    !₂[0, 0, -32], !₂[0, -80, -64], !₂[5, 15, 4], !₂[25, 10, 20], !₂[20, -40, -16],
    !₂[-40, -40, -32], !₂[245, 800, 612], !₂[-70, -50, -32], !₂[-5, -10, -4]]
  have hF_prop : ∀ F' : S0xFac 9 s0x_S24 x, F'.N = N → 0 < ⟪-F'.N 2, x 3 - x 6⟫ := by
    intro F' hFN; rw [hFN]
    simp [N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hE1 : x 3 - x 6 = !₂[-1/4, -1/4, 15/16] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  have hx62 : x 6 - x 2 = !₂[1/2, -3/2, 5/4] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  have hx52 : x 5 - x 2 = !₂[23/16, -1/2, 5/64] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  have hx40 : x 4 - x 0 = !₂[-1, -5/4, 15/8] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  have hs : cellRimScalar cellP 0 2 4 1 x = -5/16 := by
    rw [cellRimScalar]
    split_ifs with hmem
    · exact absurd hmem (by decide)
    · rw [show cellP.r 0 = 0 from rfl, show cellP.r (0 + 1) = 4 from rfl,
        show cellP.r 2 = 6 from rfl]
      simp [x, e0, e2, e6, Split.det3, PiLp.sub_apply]; norm_num
  let v0 : Fin 9 → Fin 7 := ![0, 0, 0, 0, 0, 1, 2, 2, 3]
  let F : S0xFac 9 s0x_S24 x :=
    { f := fun t y => ⟪N t, y - x (v0 t)⟫
      N := N
      hN := fun t y z => by rw [← inner_sub_right]; congr 1; abel
      zero := by
        intro t i hi
        fin_cases t <;> fin_cases i <;>
          (try (exfalso; revert hi; decide)) <;>
          (simp [v0, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
      neg := by
        intro t i hi
        fin_cases t <;> fin_cases i <;>
          (try (exfalso; revert hi; decide)) <;>
          (simp [v0, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num) }
  refine ⟨x, F, ?_⟩
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hsub3 : x 3 - x 1 = (1/4 : ℝ) • e0 + e2 + (7/4 : ℝ) • e6 := by simp [x]
  have hsub4 : x 4 - x 1 = (1/4 : ℝ) • e0 + (1/2 : ℝ) • e2 + (3/2 : ℝ) • e6 := by simp [x]
  have hsub5 : x 5 - x 1 = e0 + (1/8 : ℝ) • e2 + (1/16 : ℝ) • e6 := by simp [x]
  have h3a : oblX0 x 3 = 1/4 := by simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]; norm_num
  have h3b : oblX2 x 3 = 1 := by simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]; norm_num
  have h3c : oblX6 x 3 = 7/4 := by simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]; norm_num
  have h4a : oblX0 x 4 = 1/4 := by simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]; norm_num
  have h4b : oblX2 x 4 = 1/2 := by simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]; norm_num
  have h4c : oblX6 x 4 = 3/2 := by simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]; norm_num
  have h5a : oblX0 x 5 = 1 := by simp [oblX0, det24, vol3, hsub5, hx0, hx2, hx6, e0, e2, e6]; norm_num
  have h5b : oblX2 x 5 = 1/8 := by simp [oblX2, det24, vol3, hx0, hsub5, hx2, hx6, e0, e2, e6]; norm_num
  have h5c : oblX6 x 5 = 1/16 := by simp [oblX6, det24, vol3, hx0, hx2, hsub5, hx6, e0, e2, e6]; norm_num
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, hF_prop F rfl, ?_, ?_⟩
  · simp [omega3, h3a, h3b, h3c]
  · simp [omega4, h4a, h4b, h4c]; norm_num
  · simp [omega5, h5a, h5b, h5c]
  · simp [Delta24, omega3, omega4, omega5, h3a, h3b, h3c, h4a, h4b, h4c, h5a, h5b, h5c]; norm_num
  · simp [hx0, hx2, e0, e2, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hx0, hx6, e0, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [hx2, hx6, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · rw [h3b]
  · rw [h3c]; norm_num
  · rw [hE1]
    refine dForm_P_0_3_neg !₂[-1/4, -1/4, 15/16] ?_ ?_ ?_ ?_ <;>
      (simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · rw [hForm_P_0_3_iff, hs, hE1, hx62, hx52, hx40]
    constructor <;> (simp [Split.det3]; norm_num)

end Minimality.T24.Cell
