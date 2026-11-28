module

public import Minimality.Type24CorePieces12

/-!
# Type 24 Core Pieces 13 (Task GW)

The two apex systems `(a = 3, m = 2, σ = -1)` and `(a = 1, m = 3, σ = +1)` on
`WallE_cellP_t7_32_36` (`cellP`, facet `7 = 236`, rim `rP = ![0, 4, 6, 2, 5]`):

- **GW1 (Named `dForm` and `hForm` characterizations):**
  - `dForm_P_3_2_neg_iff` / `dForm_P_3_2_neg`: `dForm` for `(3, 2, -1)` holds iff
    `z_2 < z_6 < min(z_0, z_4, z_5)`.
  - `hForm_P_3_2_iff`: `hForm` for `(3, 2, -1)` holds iff
    `0 < s * det3 (x 0 - x 6) (x 5 - x 2) w` and `0 < s * det3 (x 4 - x 6) (x 5 - x 2) w`.
  - `dForm_P_1_3_pos_iff` / `dForm_P_1_3_pos`: `dForm` for `(1, 3, +1)` holds iff
    `z_6 < z_2 < min(z_0, z_4, z_5)`.
  - `hForm_P_1_3_iff`: `hForm` for `(1, 3, +1)` holds iff
    `0 < s * det3 (x 0 - x 2) (x 6 - x 4) w` and `0 < s * det3 (x 5 - x 2) (x 6 - x 4) w`.
- **GW2 (Window wall elimination, `z_2 = z_6` crossing handoff, and counterexample to unconditional `crownE0`):**
  - `not_wallE_P_t7_of_3_2_neg` and `not_wallE_P_t7_of_1_3_pos`: window elimination via each system.
  - `pt7_depth_26_strictMono`: `l ↦ ⟪x 2, pt7W x l⟫ - ⟪x 6, pt7W x l⟫` is strictly increasing
    (its derivative is `‖x 2 - x 6‖² > 0`), explaining why `(3, 2, -1)` (`z_2 < z_6`) sits to the
    left of `(1, 3, +1)` (`z_6 < z_2`).
  - `not_wallE_P_t7_of_crown_crossing_32` and `not_wallE_P_t7_of_crown_crossing_13`: if `z_2 = z_6`
    at an interior window point `l_*` with `z_2 < min(z_0, z_4, z_5)` and `hForm > 0`, continuity
    produces a certifying point to the left (`(3, 2, -1)`) or right (`(1, 3, +1)`).
  - **Counterexample (`crownE0_not_sufficient_P_t7`):** an explicit rational `(x, F)` satisfying
    `S0xFac 9 s0x_S24 x`, `CbarIn x`, `H24K.SAT.OB1 x`, `oblX2 x 3 ≤ 1`, the crown class `+-+--`
    at `E0 = x 3 - x 2`, and a non-empty open window `(2/3, 3/4)` where all four facet forms are
    `> 0`, yet **neither `(3, 2, -1)` nor `(1, 3, +1)` holds anywhere in the window** (because
    `z_2 < z_0 < z_6` on the entire window `(2/3, 3/4)`).
  - Joint rational satisfiability examples for both `(3, 2, -1)` (at `l = 37/40`) and `(1, 3, +1)`
    (at `l = 19/20`) on a single valid `(x, F)` with `CbarIn x ∧ H24K.SAT.OB1 x ∧ oblX2 x 3 ≤ 1`
    and crown `+-+--` at `E0`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## GW1: Named `dForm` and `hForm` lemmas for `(3, 2, -1)` and `(1, 3, +1)` -/

/-- **GW1 (`(a = 3, m = 2, σ = -1)` `dForm` iff):** on `cellP`'s rim `[0, 4, 6, 2, 5]`,
all four `dForm` components of `(3, 2, -1)` are `> 0` iff `z_2 < z_6 < min(z_0, z_4, z_5)`. -/
theorem dForm_P_3_2_neg_iff (w : ℝ³) :
    (∀ j : {j : ZMod cellP.k // j ≠ 2},
      0 < ⟪dForm (fun i => x (cellP.r i)) 3 2 (-1) j, w⟫) ↔
      ⟪x 2, w⟫ < ⟪x 6, w⟫ ∧ ⟪x 6, w⟫ < ⟪x 0, w⟫ ∧
        ⟪x 6, w⟫ < ⟪x 4, w⟫ ∧ ⟪x 6, w⟫ < ⟪x 5, w⟫ := by
  rw [dForm_P_iff]
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    simp only [
      show ((0 - 3 - 1 : ZMod cellP.k).val < (2 - 3 - 1 : ZMod cellP.k).val) from by decide,
      show ((1 - 3 - 1 : ZMod cellP.k).val < (2 - 3 - 1 : ZMod cellP.k).val) from by decide,
      show ¬ ((3 - 3 - 1 : ZMod cellP.k).val < (2 - 3 - 1 : ZMod cellP.k).val) from by decide,
      show ((4 - 3 - 1 : ZMod cellP.k).val < (2 - 3 - 1 : ZMod cellP.k).val) from by decide,
      ↓reduceIte] at h0 h1 h3 h4
    dsimp [cellP, rP] at h0 h1 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h26, h60, h64, h65⟩ j hj
    fin_cases j <;> dsimp only <;>
      (split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · change 0 < (-1) * (⟪x 6, w⟫ - ⟪x 0, w⟫); linarith
    · change 0 < (-1) * (⟪x 6, w⟫ - ⟪x 4, w⟫); linarith
    · exact absurd rfl hj
    · change 0 < (-1) * (⟪x 2, w⟫ - ⟪x 6, w⟫); linarith
    · change 0 < (-1) * (⟪x 6, w⟫ - ⟪x 5, w⟫); linarith

/-- **GW1 (`(a = 3, m = 2, σ = -1)` `dForm`):** sufficient depth order `z_2 < z_6 < min(z_0, z_4, z_5)`. -/
lemma dForm_P_3_2_neg (w : ℝ³)
    (h26 : ⟪x 2, w⟫ < ⟪x 6, w⟫) (h60 : ⟪x 6, w⟫ < ⟪x 0, w⟫)
    (h64 : ⟪x 6, w⟫ < ⟪x 4, w⟫) (h65 : ⟪x 6, w⟫ < ⟪x 5, w⟫) :
    ∀ j : {j : ZMod cellP.k // j ≠ 2},
      0 < ⟪dForm (fun i => x (cellP.r i)) 3 2 (-1) j, w⟫ :=
  (dForm_P_3_2_neg_iff w).mpr ⟨h26, h60, h64, h65⟩

/-- **GW1 (`(a = 3, m = 2)` `hForm` iff):** on `cellP`'s rim `[0, 4, 6, 2, 5]`, both
`hForm` components of `(3, 2)` are `> 0` iff `0 < s * det3 (x 0 - x 6) (x 5 - x 2) w` and
`0 < s * det3 (x 4 - x 6) (x 5 - x 2) w`, where `s = cellRimScalar cellP 0 2 4 1 x`. -/
theorem hForm_P_3_2_iff (w : ℝ³) :
    (∀ j : {j : ZMod cellP.k // j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 2},
      0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) 3 2 j, w⟫) ↔
      0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 0 - x 6) (x 5 - x 2) w ∧
        0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 4 - x 6) (x 5 - x 2) w := by
  constructor
  · intro h
    have h0 := h ⟨0, by decide⟩
    have h1 := h ⟨1, by decide⟩
    simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ ⟨j, hj⟩
    simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner]
    fin_cases j
    · exact h0
    · exact h1
    · exact absurd rfl hj.2.2
    · exact absurd rfl hj.1
    · exact absurd rfl hj.2.1

/-- **GW1 (`(a = 1, m = 3, σ = +1)` `dForm` iff):** on `cellP`'s rim `[0, 4, 6, 2, 5]`,
all four `dForm` components of `(1, 3, +1)` are `> 0` iff `z_6 < z_2 < min(z_0, z_4, z_5)`. -/
theorem dForm_P_1_3_pos_iff (w : ℝ³) :
    (∀ j : {j : ZMod cellP.k // j ≠ 3},
      0 < ⟪dForm (fun i => x (cellP.r i)) 1 3 1 j, w⟫) ↔
      ⟪x 6, w⟫ < ⟪x 2, w⟫ ∧ ⟪x 2, w⟫ < ⟪x 0, w⟫ ∧
        ⟪x 2, w⟫ < ⟪x 4, w⟫ ∧ ⟪x 2, w⟫ < ⟪x 5, w⟫ := by
  rw [dForm_P_iff]
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h4 := h 4 (by decide)
    simp only [
      show ¬ ((0 - 1 - 1 : ZMod cellP.k).val < (3 - 1 - 1 : ZMod cellP.k).val) from by decide,
      show ¬ ((1 - 1 - 1 : ZMod cellP.k).val < (3 - 1 - 1 : ZMod cellP.k).val) from by decide,
      show ((2 - 1 - 1 : ZMod cellP.k).val < (3 - 1 - 1 : ZMod cellP.k).val) from by decide,
      show ¬ ((4 - 1 - 1 : ZMod cellP.k).val < (3 - 1 - 1 : ZMod cellP.k).val) from by decide,
      ↓reduceIte] at h0 h1 h2 h4
    dsimp [cellP, rP] at h0 h1 h2 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h62, h20, h24, h25⟩ j hj
    fin_cases j <;> dsimp only <;>
      (split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · change 0 < 1 * (⟪x 0, w⟫ - ⟪x 2, w⟫); linarith
    · change 0 < 1 * (⟪x 4, w⟫ - ⟪x 2, w⟫); linarith
    · change 0 < 1 * (⟪x 2, w⟫ - ⟪x 6, w⟫); linarith
    · exact absurd rfl hj
    · change 0 < 1 * (⟪x 5, w⟫ - ⟪x 2, w⟫); linarith

/-- **GW1 (`(a = 1, m = 3, σ = +1)` `dForm`):** sufficient depth order `z_6 < z_2 < min(z_0, z_4, z_5)`. -/
lemma dForm_P_1_3_pos (w : ℝ³)
    (h62 : ⟪x 6, w⟫ < ⟪x 2, w⟫) (h20 : ⟪x 2, w⟫ < ⟪x 0, w⟫)
    (h24 : ⟪x 2, w⟫ < ⟪x 4, w⟫) (h25 : ⟪x 2, w⟫ < ⟪x 5, w⟫) :
    ∀ j : {j : ZMod cellP.k // j ≠ 3},
      0 < ⟪dForm (fun i => x (cellP.r i)) 1 3 1 j, w⟫ :=
  (dForm_P_1_3_pos_iff w).mpr ⟨h62, h20, h24, h25⟩

/-- **GW1 (`(a = 1, m = 3)` `hForm` iff):** on `cellP`'s rim `[0, 4, 6, 2, 5]`, both
`hForm` components of `(1, 3)` are `> 0` iff `0 < s * det3 (x 0 - x 2) (x 6 - x 4) w` and
`0 < s * det3 (x 5 - x 2) (x 6 - x 4) w`, where `s = cellRimScalar cellP 0 2 4 1 x`. -/
theorem hForm_P_1_3_iff (w : ℝ³) :
    (∀ j : {j : ZMod cellP.k // j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3},
      0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) 1 3 j, w⟫) ↔
      0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 0 - x 2) (x 6 - x 4) w ∧
        0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 5 - x 2) (x 6 - x 4) w := by
  constructor
  · intro h
    have h0 := h ⟨0, by decide⟩
    have h4 := h ⟨4, by decide⟩
    simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner] at h0 h4
    exact ⟨h0, h4⟩
  · rintro ⟨h0, h4⟩ ⟨j, hj⟩
    simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner]
    fin_cases j
    · exact h0
    · exact absurd rfl hj.1
    · exact absurd rfl hj.2.1
    · exact absurd rfl hj.2.2
    · exact h4

/-! ## GW2: Window elimination, `z_2 = z_6` crossing handoff, and counterexample -/

/-- **GW2 (`P.t7_32_36` via `(3, 2, -1)`):** on the open window `(l_4, l_K)`, if
`z_2 < z_6 < min(z_0, z_4, z_5)` and `hForm (3, 2)` is `> 0` at `pt7W x l`, then
`WallE_cellP_t7_32_36 x F` fails. -/
theorem not_wallE_P_t7_of_3_2_neg (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (ht1 : 1 - oblX2 x 3 < l) (hl4 : pt7L4 F < l) (hlc : l < oblX6 x 3)
    (hl2 : l < (-F.f 2 (x 3)) / (-F.f 2 (x 6)))
    (h26 : ⟪x 2, pt7W x l⟫ < ⟪x 6, pt7W x l⟫) (h60 : ⟪x 6, pt7W x l⟫ < ⟪x 0, pt7W x l⟫)
    (h64 : ⟪x 6, pt7W x l⟫ < ⟪x 4, pt7W x l⟫) (h65 : ⟪x 6, pt7W x l⟫ < ⟪x 5, pt7W x l⟫)
    (hh0 : 0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 0 - x 6) (x 5 - x 2) (pt7W x l))
    (hh1 : 0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 4 - x 6) (x 5 - x 2) (pt7W x l)) :
    ¬ WallE_cellP_t7_32_36 x F :=
  not_wallE_P_t7_of_apex_interior F hl0 hl1 (pt7_window_facets F hC ht1 hl4 hlc hl2)
    (a := 3) (m := 2) (by decide) (by decide) (Or.inr rfl)
    ((hForm_P_3_2_iff (pt7W x l)).mpr ⟨hh0, hh1⟩)
    (dForm_P_3_2_neg (pt7W x l) h26 h60 h64 h65)

/-- **GW2 (`P.t7_32_36` via `(1, 3, +1)`):** on the open window `(l_4, l_K)`, if
`z_6 < z_2 < min(z_0, z_4, z_5)` and `hForm (1, 3)` is `> 0` at `pt7W x l`, then
`WallE_cellP_t7_32_36 x F` fails. -/
theorem not_wallE_P_t7_of_1_3_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (ht1 : 1 - oblX2 x 3 < l) (hl4 : pt7L4 F < l) (hlc : l < oblX6 x 3)
    (hl2 : l < (-F.f 2 (x 3)) / (-F.f 2 (x 6)))
    (h62 : ⟪x 6, pt7W x l⟫ < ⟪x 2, pt7W x l⟫) (h20 : ⟪x 2, pt7W x l⟫ < ⟪x 0, pt7W x l⟫)
    (h24 : ⟪x 2, pt7W x l⟫ < ⟪x 4, pt7W x l⟫) (h25 : ⟪x 2, pt7W x l⟫ < ⟪x 5, pt7W x l⟫)
    (hh0 : 0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 0 - x 2) (x 6 - x 4) (pt7W x l))
    (hh4 : 0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 5 - x 2) (x 6 - x 4) (pt7W x l)) :
    ¬ WallE_cellP_t7_32_36 x F :=
  not_wallE_P_t7_of_apex_interior F hl0 hl1 (pt7_window_facets F hC ht1 hl4 hlc hl2)
    (a := 1) (m := 3) (by decide) (by decide) (Or.inl rfl)
    ((hForm_P_1_3_iff (pt7W x l)).mpr ⟨hh0, hh4⟩)
    (dForm_P_1_3_pos (pt7W x l) h62 h20 h24 h25)

/-- **GW2 (Monotonicity of `z_2 - z_6` along `pt7W`):** `l ↦ ⟪x 2, pt7W x l⟫ - ⟪x 6, pt7W x l⟫`
is strictly increasing whenever `x 2 ≠ x 6`, with slope `‖x 2 - x 6‖² > 0`. -/
theorem pt7_depth_26_strictMono (hne : x 2 ≠ x 6) :
    StrictMono (fun l : ℝ => ⟪x 2, pt7W x l⟫ - ⟪x 6, pt7W x l⟫) := by
  intro l₁ l₂ hl
  have hdiff : pt7W x l₂ - pt7W x l₁ = (l₂ - l₁) • (x 2 - x 6) := by
    simp only [pt7W]
    ext i
    simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
    ring
  have hsub : (⟪x 2, pt7W x l₂⟫ - ⟪x 6, pt7W x l₂⟫) - (⟪x 2, pt7W x l₁⟫ - ⟪x 6, pt7W x l₁⟫) =
      (l₂ - l₁) * ⟪x 2 - x 6, x 2 - x 6⟫ := by
    calc (⟪x 2, pt7W x l₂⟫ - ⟪x 6, pt7W x l₂⟫) - (⟪x 2, pt7W x l₁⟫ - ⟪x 6, pt7W x l₁⟫)
        = ⟪x 2 - x 6, pt7W x l₂ - pt7W x l₁⟫ := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
      _ = (l₂ - l₁) * ⟪x 2 - x 6, x 2 - x 6⟫ := by
          rw [hdiff, real_inner_smul_right]
  have hpos : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  linarith [mul_pos (sub_pos.mpr hl) hpos]

private lemma continuous_pt7W (x : Fin 7 → ℝ³) : Continuous (pt7W x) := by
  unfold pt7W
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

/-- **GW2 (Crossing handoff to `(3, 2, -1)`):** if at an interior window point `l_*` we have
`z_2 = z_6 < min(z_0, z_4, z_5)` and `hForm (3, 2) > 0`, then `(3, 2, -1)` holds slightly to the
left of `l_*` inside the window, closing `WallE_cellP_t7_32_36`. -/
theorem not_wallE_P_t7_of_crown_crossing_32 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hne : x 2 ≠ x 6) {l_star : ℝ}
    (hl0 : 0 < l_star) (hl1 : l_star < 1)
    (ht1 : 1 - oblX2 x 3 < l_star) (hl4 : pt7L4 F < l_star) (hlc : l_star < oblX6 x 3)
    (hl2 : l_star < (-F.f 2 (x 3)) / (-F.f 2 (x 6)))
    (h26 : ⟪x 2, pt7W x l_star⟫ = ⟪x 6, pt7W x l_star⟫)
    (h60 : ⟪x 6, pt7W x l_star⟫ < ⟪x 0, pt7W x l_star⟫)
    (h64 : ⟪x 6, pt7W x l_star⟫ < ⟪x 4, pt7W x l_star⟫)
    (h65 : ⟪x 6, pt7W x l_star⟫ < ⟪x 5, pt7W x l_star⟫)
    (hh0 : 0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 0 - x 6) (x 5 - x 2) (pt7W x l_star))
    (hh1 : 0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 4 - x 6) (x 5 - x 2) (pt7W x l_star)) :
    ¬ WallE_cellP_t7_32_36 x F := by
  have ev_open : ∀ᶠ l in nhds l_star,
      0 < l ∧ l < 1 ∧ 1 - oblX2 x 3 < l ∧ pt7L4 F < l ∧ l < oblX6 x 3 ∧
      l < (-F.f 2 (x 3)) / (-F.f 2 (x 6)) ∧
      ⟪x 6, pt7W x l⟫ < ⟪x 0, pt7W x l⟫ ∧
      ⟪x 6, pt7W x l⟫ < ⟪x 4, pt7W x l⟫ ∧
      ⟪x 6, pt7W x l⟫ < ⟪x 5, pt7W x l⟫ ∧
      0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 0 - x 6) (x 5 - x 2) (pt7W x l) ∧
      0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 4 - x 6) (x 5 - x 2) (pt7W x l) := by
    refine (eventually_gt_nhds hl0).and <| (eventually_lt_nhds hl1).and <|
      (eventually_gt_nhds ht1).and <| (eventually_gt_nhds hl4).and <|
      (eventually_lt_nhds hlc).and <| (eventually_lt_nhds hl2).and ?_
    have c0 : Continuous (fun l => ⟪x 0, pt7W x l⟫) := continuous_const.inner (continuous_pt7W x)
    have c4 : Continuous (fun l => ⟪x 4, pt7W x l⟫) := continuous_const.inner (continuous_pt7W x)
    have c5 : Continuous (fun l => ⟪x 5, pt7W x l⟫) := continuous_const.inner (continuous_pt7W x)
    have c6 : Continuous (fun l => ⟪x 6, pt7W x l⟫) := continuous_const.inner (continuous_pt7W x)
    have ch0 : Continuous (fun l => cellRimScalar cellP 0 2 4 1 x *
        Split.det3 (x 0 - x 6) (x 5 - x 2) (pt7W x l)) := by
      simp only [Split.det3_eq_inner]
      exact continuous_const.mul (continuous_const.inner (continuous_pt7W x))
    have ch1 : Continuous (fun l => cellRimScalar cellP 0 2 4 1 x *
        Split.det3 (x 4 - x 6) (x 5 - x 2) (pt7W x l)) := by
      simp only [Split.det3_eq_inner]
      exact continuous_const.mul (continuous_const.inner (continuous_pt7W x))
    exact (c6.continuousAt.eventually_lt c0.continuousAt h60).and <|
      (c6.continuousAt.eventually_lt c4.continuousAt h64).and <|
      (c6.continuousAt.eventually_lt c5.continuousAt h65).and <|
      (continuousAt_const.eventually_lt ch0.continuousAt hh0).and
      (continuousAt_const.eventually_lt ch1.continuousAt hh1)
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.mp ev_open
  let l := l_star - δ / 2
  have hl_dist : dist l l_star < δ := by
    rw [Real.dist_eq, show l - l_star = -(δ / 2) by simp [l], abs_neg, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hl0', hl1', ht1', hl4', hlc', hl2', h60', h64', h65', hh0', hh1'⟩ := hP hl_dist
  have h26' : ⟪x 2, pt7W x l⟫ < ⟪x 6, pt7W x l⟫ := by
    have hm := pt7_depth_26_strictMono hne (show l < l_star by simp [l]; linarith)
    linarith
  exact not_wallE_P_t7_of_3_2_neg F hC hl0' hl1' ht1' hl4' hlc' hl2' h26' h60' h64' h65' hh0' hh1'

/-- **GW2 (Crossing handoff to `(1, 3, +1)`):** if at an interior window point `l_*` we have
`z_2 = z_6 < min(z_0, z_4, z_5)` and `hForm (1, 3) > 0`, then `(1, 3, +1)` holds slightly to the
right of `l_*` inside the window, closing `WallE_cellP_t7_32_36`. -/
theorem not_wallE_P_t7_of_crown_crossing_13 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hne : x 2 ≠ x 6) {l_star : ℝ}
    (hl0 : 0 < l_star) (hl1 : l_star < 1)
    (ht1 : 1 - oblX2 x 3 < l_star) (hl4 : pt7L4 F < l_star) (hlc : l_star < oblX6 x 3)
    (hl2 : l_star < (-F.f 2 (x 3)) / (-F.f 2 (x 6)))
    (h26 : ⟪x 2, pt7W x l_star⟫ = ⟪x 6, pt7W x l_star⟫)
    (h20 : ⟪x 2, pt7W x l_star⟫ < ⟪x 0, pt7W x l_star⟫)
    (h24 : ⟪x 2, pt7W x l_star⟫ < ⟪x 4, pt7W x l_star⟫)
    (h25 : ⟪x 2, pt7W x l_star⟫ < ⟪x 5, pt7W x l_star⟫)
    (hh0 : 0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 0 - x 2) (x 6 - x 4) (pt7W x l_star))
    (hh4 : 0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 5 - x 2) (x 6 - x 4) (pt7W x l_star)) :
    ¬ WallE_cellP_t7_32_36 x F := by
  have ev_open : ∀ᶠ l in nhds l_star,
      0 < l ∧ l < 1 ∧ 1 - oblX2 x 3 < l ∧ pt7L4 F < l ∧ l < oblX6 x 3 ∧
      l < (-F.f 2 (x 3)) / (-F.f 2 (x 6)) ∧
      ⟪x 2, pt7W x l⟫ < ⟪x 0, pt7W x l⟫ ∧
      ⟪x 2, pt7W x l⟫ < ⟪x 4, pt7W x l⟫ ∧
      ⟪x 2, pt7W x l⟫ < ⟪x 5, pt7W x l⟫ ∧
      0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 0 - x 2) (x 6 - x 4) (pt7W x l) ∧
      0 < cellRimScalar cellP 0 2 4 1 x * Split.det3 (x 5 - x 2) (x 6 - x 4) (pt7W x l) := by
    refine (eventually_gt_nhds hl0).and <| (eventually_lt_nhds hl1).and <|
      (eventually_gt_nhds ht1).and <| (eventually_gt_nhds hl4).and <|
      (eventually_lt_nhds hlc).and <| (eventually_lt_nhds hl2).and ?_
    have c0 : Continuous (fun l => ⟪x 0, pt7W x l⟫) := continuous_const.inner (continuous_pt7W x)
    have c2 : Continuous (fun l => ⟪x 2, pt7W x l⟫) := continuous_const.inner (continuous_pt7W x)
    have c4 : Continuous (fun l => ⟪x 4, pt7W x l⟫) := continuous_const.inner (continuous_pt7W x)
    have c5 : Continuous (fun l => ⟪x 5, pt7W x l⟫) := continuous_const.inner (continuous_pt7W x)
    have ch0 : Continuous (fun l => cellRimScalar cellP 0 2 4 1 x *
        Split.det3 (x 0 - x 2) (x 6 - x 4) (pt7W x l)) := by
      simp only [Split.det3_eq_inner]
      exact continuous_const.mul (continuous_const.inner (continuous_pt7W x))
    have ch4 : Continuous (fun l => cellRimScalar cellP 0 2 4 1 x *
        Split.det3 (x 5 - x 2) (x 6 - x 4) (pt7W x l)) := by
      simp only [Split.det3_eq_inner]
      exact continuous_const.mul (continuous_const.inner (continuous_pt7W x))
    exact (c2.continuousAt.eventually_lt c0.continuousAt h20).and <|
      (c2.continuousAt.eventually_lt c4.continuousAt h24).and <|
      (c2.continuousAt.eventually_lt c5.continuousAt h25).and <|
      (continuousAt_const.eventually_lt ch0.continuousAt hh0).and
      (continuousAt_const.eventually_lt ch4.continuousAt hh4)
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.mp ev_open
  let l := l_star + δ / 2
  have hl_dist : dist l l_star < δ := by
    rw [Real.dist_eq, show l - l_star = δ / 2 by simp [l], abs_of_pos (by linarith)]
    linarith
  obtain ⟨hl0', hl1', ht1', hl4', hlc', hl2', h20', h24', h25', hh0', hh4'⟩ := hP hl_dist
  have h62' : ⟪x 6, pt7W x l⟫ < ⟪x 2, pt7W x l⟫ := by
    have hm := pt7_depth_26_strictMono hne (show l_star < l by simp [l]; linarith)
    linarith
  exact not_wallE_P_t7_of_1_3_pos F hC hl0' hl1' ht1' hl4' hlc' hl2' h62' h20' h24' h25' hh0' hh4'

/-! ## Joint rational satisfiability and counterexample to unconditional `crownE0` -/

private lemma pt7_fac_apply (F : S0xFac 9 s0x_S24 x) (w : ℝ³) :
    (∀ i, 0 < ⟪(wall_cellP_t7_32_36 F).fac i, w⟫) ↔
      0 < ⟪-F.N 0, w⟫ ∧ 0 < ⟪-F.N 1, w⟫ ∧ 0 < ⟪-F.N 2, w⟫ ∧ 0 < ⟪-F.N 4, w⟫ := by
  constructor
  · intro h
    have hn : (wall_cellP_t7_32_36 F).n = 4 := rfl
    exact ⟨h ⟨0, by rw [hn]; decide⟩, h ⟨1, by rw [hn]; decide⟩,
      h ⟨2, by rw [hn]; decide⟩, h ⟨3, by rw [hn]; decide⟩⟩
  · rintro ⟨h0, h1, h2, h4⟩ i; fin_cases i <;> assumption

/-- **GW2 counterexample (`not_wallE_P_t7_of_crownE0` is false from `+-+--` + region facts alone):**
there exists a rational `(x, F)` satisfying `S0xFac 9 s0x_S24 x`, `CbarIn x`, `H24K.SAT.OB1 x`,
`oblX2 x 3 ≤ 1`, and the crown class `+-+--` at `E0 = x 3 - x 2` (`z_3 > z_0, z_5 < z_0,
z_6 > z_0, z_1 < z_0`), with non-empty open facet window `(2/3, 3/4)`, such that at EVERY
window point `pt7W x l` (`2/3 < l < 3/4`, indeed whenever all 4 facet forms of
`wall_cellP_t7_32_36` are `> 0` and `0 < l < 1`), neither `(3, 2, -1)` nor `(1, 3, +1)` holds. -/
theorem crownE0_not_sufficient_P_t7 :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ oblX2 x 3 ≤ 1 ∧
      ⟪x 0, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ ∧
      ⟪x 5, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ ∧
      ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ ∧
      ⟪x 1, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ ∧
      (∀ l : ℝ, 2/3 < l → l < 3/4 → ∀ i, 0 < ⟪(wall_cellP_t7_32_36 F).fac i, pt7W x l⟫) ∧
      (∀ l : ℝ, 0 < l → l < 1 →
        (∀ i, 0 < ⟪(wall_cellP_t7_32_36 F).fac i, pt7W x l⟫) →
        ¬ (∀ j : {j : ZMod cellP.k // j ≠ 2},
            0 < ⟪dForm (fun i => x (cellP.r i)) 3 2 (-1) j, pt7W x l⟫) ∧
        ¬ (∀ j : {j : ZMod cellP.k // j ≠ 3},
            0 < ⟪dForm (fun i => x (cellP.r i)) 1 3 1 j, pt7W x l⟫)) := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[-1/2, 1, 0]
  let e6 : ℝ³ := !₂[0, -1, 1/2]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/4 : ℝ) • e0 + e2 + (7/4 : ℝ) • e6,
    (1/2 : ℝ) • e0 + (1/2 : ℝ) • e2 + (3/2 : ℝ) • e6,
    (15/16 : ℝ) • e0 + (1/8 : ℝ) • e2 + (1/16 : ℝ) • e6,
    e6]
  let N : Fin 9 → ℝ³ := ![
    !₂[0, 0, -64],
    !₂[0, -32, -64],
    !₂[2, 3, 2],
    !₂[20, 18, 44],
    !₂[16, -24, -16],
    !₂[-32, -16, -32],
    !₂[98, 153, 278],
    !₂[-56, -20, -24],
    !₂[-4, -10, 4]]
  let v0 : Fin 9 → Fin 7 := ![0, 0, 0, 0, 0, 1, 2, 2, 3]
  let F : S0xFac 9 s0x_S24 x :=
    { f := fun t y => ⟪N t, y - x (v0 t)⟫
      N := N
      hN := fun t y z => by
        rw [← inner_sub_right]
        congr 1
        abel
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
  have hsub4 : x 4 - x 1 = (1/2 : ℝ) • e0 + (1/2 : ℝ) • e2 + (3/2 : ℝ) • e6 := by simp [x]
  have hsub5 : x 5 - x 1 = (15/16 : ℝ) • e0 + (1/8 : ℝ) • e2 + (1/16 : ℝ) • e6 := by simp [x]
  have h3a : oblX0 x 3 = 1/4 := by simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]; norm_num
  have h3b : oblX2 x 3 = 1 := by simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]; norm_num
  have h3c : oblX6 x 3 = 7/4 := by simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]
  have h4a : oblX0 x 4 = 1/2 := by simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]; norm_num
  have h4b : oblX2 x 4 = 1/2 := by simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]; norm_num
  have h4c : oblX6 x 4 = 3/2 := by simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]
  have h5a : oblX0 x 5 = 15/16 := by simp [oblX0, det24, vol3, hsub5, hx0, hx2, hx6, e0, e2, e6]; norm_num
  have h5b : oblX2 x 5 = 1/8 := by simp [oblX2, det24, vol3, hx0, hsub5, hx2, hx6, e0, e2, e6]; norm_num
  have h5c : oblX6 x 5 = 1/16 := by simp [oblX6, det24, vol3, hx0, hx2, hsub5, hx6, e0, e2, e6]
  have hF : ∀ F' : S0xFac 9 s0x_S24 x, F'.N = N →
      (∀ l : ℝ, 2/3 < l → l < 3/4 → ∀ i, 0 < ⟪(wall_cellP_t7_32_36 F').fac i, pt7W x l⟫) ∧
      (∀ l : ℝ, 0 < l → l < 1 →
        (∀ i, 0 < ⟪(wall_cellP_t7_32_36 F').fac i, pt7W x l⟫) →
        ¬ (∀ j : {j : ZMod cellP.k // j ≠ 2},
            0 < ⟪dForm (fun i => x (cellP.r i)) 3 2 (-1) j, pt7W x l⟫) ∧
        ¬ (∀ j : {j : ZMod cellP.k // j ≠ 3},
            0 < ⟪dForm (fun i => x (cellP.r i)) 1 3 1 j, pt7W x l⟫)) := by
    intro F' hFN
    refine ⟨?_, ?_⟩
    · intro l hl23 hl34
      rw [pt7_fac_apply, hFN]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (simp [pt7W, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; linarith)
    · intro l hl0 hl1 hfac
      rw [pt7_fac_apply, hFN] at hfac
      have hf2 : 0 < ⟪-N 2, pt7W x l⟫ := hfac.2.2.1
      have hf4 : 0 < ⟪-N 4, pt7W x l⟫ := hfac.2.2.2
      simp [pt7W, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three] at hf2 hf4
      have hz06 : ⟪x 0, pt7W x l⟫ < ⟪x 6, pt7W x l⟫ := by
        simp [pt7W, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; linarith
      have hz26 : ⟪x 2, pt7W x l⟫ < ⟪x 6, pt7W x l⟫ := by
        simp [pt7W, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; linarith
      refine ⟨?_, ?_⟩
      · rw [dForm_P_3_2_neg_iff]
        intro h
        linarith [h.2.1]
      · rw [dForm_P_1_3_pos_iff]
        intro h
        linarith [h.1]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, (hF F rfl).1, (hF F rfl).2⟩
  · simp [omega3, h3a, h3b, h3c]
  · simp [omega4, h4a, h4b, h4c]; norm_num
  · simp [omega5, h5a, h5b, h5c]; norm_num
  · simp [Delta24, omega3, omega4, omega5, h3a, h3b, h3c, h4a, h4b, h4c, h5a, h5b, h5c]; norm_num
  · simp [hx0, hx2, e0, e2, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hx0, hx6, e0, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [hx2, hx6, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · rw [h3b]
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]

/-- **GW1/GW2 joint rational satisfiability for both `(3, 2, -1)` and `(1, 3, +1)`:**
there exists a rational `(x, F)` satisfying `S0xFac 9 s0x_S24 x`, `CbarIn x`, `H24K.SAT.OB1 x`,
`oblX2 x 3 ≤ 1`, and crown `+-+--` at `E0 = x 3 - x 2`, such that:
- at `l = 37/40`, all four facet forms of `wall_cellP_t7_32_36`, `dForm (3, 2, -1)`, and
  `hForm (3, 2)` hold (giving `¬ WallE_cellP_t7_32_36 x F` via `not_wallE_P_t7_of_3_2_neg`), and
- at `l = 47/50`, all four facet forms of `wall_cellP_t7_32_36`, `dForm (1, 3, +1)`, and
  `hForm (1, 3)` hold (giving `¬ WallE_cellP_t7_32_36 x F` via `not_wallE_P_t7_of_1_3_pos`). -/
example :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ oblX2 x 3 ≤ 1 ∧
      ⟪x 0, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ ∧
      ⟪x 5, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ ∧
      ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ ∧
      ⟪x 1, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ ∧
      ((∀ i, 0 < ⟪(wall_cellP_t7_32_36 F).fac i, pt7W x (37/40)⟫) ∧
       (∀ j : {j : ZMod cellP.k // j ≠ 2},
         0 < ⟪dForm (fun i => x (cellP.r i)) 3 2 (-1) j, pt7W x (37/40)⟫) ∧
       (∀ j : {j : ZMod cellP.k // j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 2},
         0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) 3 2 j,
           pt7W x (37/40)⟫)) ∧
      ((∀ i, 0 < ⟪(wall_cellP_t7_32_36 F).fac i, pt7W x (47/50)⟫) ∧
       (∀ j : {j : ZMod cellP.k // j ≠ 3},
         0 < ⟪dForm (fun i => x (cellP.r i)) 1 3 1 j, pt7W x (47/50)⟫) ∧
       (∀ j : {j : ZMod cellP.k // j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3},
         0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) 1 3 j,
           pt7W x (47/50)⟫)) := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 1, 0]
  let e6 : ℝ³ := !₂[0, -1, 1/2]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/4 : ℝ) • e0 + e2 + (7/4 : ℝ) • e6,
    (1/4 : ℝ) • e0 + (1/2 : ℝ) • e2 + (3/2 : ℝ) • e6,
    e0 + (1/8 : ℝ) • e2 + (1/16 : ℝ) • e6,
    e6]
  let N : Fin 9 → ℝ³ := ![
    !₂[0, 0, -64],
    !₂[0, -32, -64],
    !₂[2, 2, -4],
    !₂[20, -6, 12],
    !₂[16, -24, -16],
    !₂[-32, 0, 0],
    !₂[98, 111, 194],
    !₂[-56, 8, 32],
    !₂[-4, -2, 4]]
  have hw47 : pt7W x (47/50) = !₂[1/4, 13/100, 81/200] := by
    ext i; fin_cases i <;> simp [pt7W, x, e0, e2, e6] <;> norm_num
  have hx02 : x 0 - x 2 = !₂[1, -1, 0] := by
    ext i; fin_cases i <;> simp [x, e0, e2]
  have hx52 : x 5 - x 2 = !₂[1, -15/16, 1/32] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  have hx64 : x 6 - x 4 = !₂[-1/4, 0, -1/4] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  let v0 : Fin 9 → Fin 7 := ![0, 0, 0, 0, 0, 1, 2, 2, 3]
  let F : S0xFac 9 s0x_S24 x :=
    { f := fun t y => ⟪N t, y - x (v0 t)⟫
      N := N
      hN := fun t y z => by
        rw [← inner_sub_right]
        congr 1
        abel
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
  have h3a : oblX0 x 3 = 1/4 := by simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]
  have h3b : oblX2 x 3 = 1 := by simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]; norm_num
  have h3c : oblX6 x 3 = 7/4 := by simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]
  have h4a : oblX0 x 4 = 1/4 := by simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]
  have h4b : oblX2 x 4 = 1/2 := by simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]; norm_num
  have h4c : oblX6 x 4 = 3/2 := by simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]
  have h5a : oblX0 x 5 = 1 := by simp [oblX0, det24, vol3, hsub5, hx0, hx2, hx6, e0, e2, e6]
  have h5b : oblX2 x 5 = 1/8 := by simp [oblX2, det24, vol3, hx0, hsub5, hx2, hx6, e0, e2, e6]; norm_num
  have h5c : oblX6 x 5 = 1/16 := by simp [oblX6, det24, vol3, hx0, hx2, hsub5, hx6, e0, e2, e6]
  have hF : ∀ F' : S0xFac 9 s0x_S24 x, F'.N = N →
      (∀ i, 0 < ⟪(wall_cellP_t7_32_36 F').fac i, pt7W x (37/40)⟫) ∧
      (∀ i, 0 < ⟪(wall_cellP_t7_32_36 F').fac i, pt7W x (47/50)⟫) := by
    intro F' hFN
    refine ⟨?_, ?_⟩
    · rw [pt7_fac_apply, hFN]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (simp [pt7W, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
    · rw [pt7_fac_apply, hFN]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (simp [pt7W, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  have hs : cellRimScalar cellP 0 2 4 1 x = -1/4 := by
    rw [cellRimScalar]
    split_ifs with hmem
    · exact absurd hmem (by decide)
    · rw [show cellP.r 0 = 0 from rfl, show cellP.r (0 + 1) = 4 from rfl,
        show cellP.r 2 = 6 from rfl]
      simp [x, e0, e2, e6, Split.det3, PiLp.sub_apply]; norm_num
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    ⟨(hF F rfl).1, ?_, ?_⟩, ⟨(hF F rfl).2, ?_, ?_⟩⟩
  · simp [omega3, h3a, h3b, h3c]; try norm_num
  · simp [omega4, h4a, h4b, h4c]; try norm_num
  · simp [omega5, h5a, h5b, h5c]; try norm_num
  · simp [Delta24, omega3, omega4, omega5, h3a, h3b, h3c, h4a, h4b, h4c, h5a, h5b, h5c]; try norm_num
  · simp [hx0, hx2, e0, e2, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [hx0, hx6, e0, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [hx2, hx6, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · rw [h3b]
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  · refine dForm_P_3_2_neg (pt7W x (37/40)) ?_ ?_ ?_ ?_ <;>
      (simp [pt7W, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · rw [hForm_P_3_2_iff, hs]
    constructor <;>
      (simp [pt7W, x, e0, e2, e6, Split.det3, PiLp.sub_apply]; norm_num)
  · rw [hw47]
    refine dForm_P_1_3_pos !₂[1/4, 13/100, 81/200] ?_ ?_ ?_ ?_ <;>
      (simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · rw [hForm_P_1_3_iff, hs, hw47, hx02, hx52, hx64]
    constructor <;> (simp [Split.det3]; norm_num)

end Minimality.T24.Cell
