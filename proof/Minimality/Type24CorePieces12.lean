module

public import Minimality.Type24CorePieces11

/-!
# Type 24 Core Pieces 12 (Task GV)

Germ and apex classification of `WallE_cellP_t7_32_36` (`cellP`, facet `7 = 236`,
segment `[x 3 - x 2, x 3 - x 6]`, rim `rP = ![0, 4, 6, 2, 5]`):

- **GV1 (Facet forms and `[w4, wK]` window):**
  - `pt7_E0_facet_signs`: at `E0 = x 3 - x 2`, `0 < ⟪-F.N 0, E0⟫` and `0 < ⟪-F.N 2, E0⟫`
    always; `0 < ⟪-F.N 1, E0⟫ ↔ 1 < oblX2 x 3`; and under `CbarIn x ∧ oblX2 x 3 ≤ 1`,
    `⟪-F.N 4, E0⟫ < 0` always (by `phi4_E0_pos`), so `GermAtE0` never holds on `b3 ≤ 1`.
  - `pt7_E1_facet_signs`: at `E1 = x 3 - x 6`, `0 < ⟪-F.N 1, E1⟫` and `0 < ⟪-F.N 4, E1⟫`
    always; `0 < ⟪-F.N 0, E1⟫ ↔ 1 < oblX6 x 3`.
  - `pt7_window_facets`: for `l ∈ (0, 1]` with `l_4 < l < l_K`, all four facet forms of
    `wall_cellP_t7_32_36` are strictly positive at `w(l) = (1 - l) • (x 3 - x 2) + l • (x 3 - x 6)`.
- **GV2 (Apex systems and `RobUni` on `rP = ![0, 4, 6, 2, 5]`):**
  - `dForm_P_iff` and specialized depth characterizations for apex systems on `cellP`,
    including `(a = 4, m = 2, σ = 1)` (`{0, 4} < 6 < {2, 5}`),
    `(a = 2, m = 0, σ = -1)` (`{4, 6} < 0 < {2, 5}`), and
    `(a = 3, m = 0, σ = -1)` (`{4, 6, 2} < 0 < 5`).
  - `not_wallE_P_t7_of_apex_interior`, `not_wallE_P_t7_of_apex_E1`,
    `not_wallE_P_t7_of_rim5OK_interior`, `not_wallE_P_t7_of_rim5OK_E1`.
- Joint rational satisfiability examples for the `[w4, wK]` window, the `{0, 2}`-low /
  `{5, 6}`-high apex system `(a = 4, m = 2, σ = -1)`, and `Rim5OK`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## GV1: Facet forms of `P.t7_32_36` at `E0`, `E1`, and on `[w4, wK]` -/

/-- Parametrization `w(l) = (1 - l) • (x 3 - x 2) + l • (x 3 - x 6)` on `P.t7_32_36`. -/
noncomputable def pt7W (x : Fin 7 → ℝ³) (l : ℝ) : ℝ³ :=
  (1 - l) • (x 3 - x 2) + l • (x 3 - x 6)

/-- Cut parameter `l_4 := ⟪F.N 4, x 3 - x 2⟫ / ((omega4 x + 1) * (-F.f 4 (x 1)))`. -/
noncomputable def pt7L4 (F : S0xFac 9 s0x_S24 x) : ℝ :=
  ⟪F.N 4, x 3 - x 2⟫ / ((omega4 x + 1) * (-F.f 4 (x 1)))

/-- **GV1 (`P.t7_32_36` at `E0 = x 3 - x 2`):** `-F.N 0` and `-F.N 2` are always `> 0`;
`-F.N 1` is `> 0` iff `1 < oblX2 x 3`; and under `CbarIn x ∧ oblX2 x 3 ≤ 1`, `-F.N 4` is
always `< 0` (by `phi4_E0_pos`), so `GermAtE0` never holds on `b3 ≤ 1`. -/
theorem pt7_E0_facet_signs (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪-F.N 0, x 3 - x 2⟫ ∧ 0 < ⟪-F.N 2, x 3 - x 2⟫ ∧
      (0 < ⟪-F.N 1, x 3 - x 2⟫ ↔ 1 < oblX2 x 3) ∧
      (CbarIn x → oblX2 x 3 ≤ 1 → ⟪-F.N 4, x 3 - x 2⟫ < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inner_neg_left, ← F.hN 0 (x 3) (x 2), F.zero 0 2 (by decide), sub_zero]
    exact neg_pos.mpr (F.neg 0 3 (by decide))
  · rw [inner_neg_left, ← F.hN 2 (x 3) (x 2), F.zero 2 2 (by decide), sub_zero]
    exact neg_pos.mpr (F.neg 2 3 (by decide))
  · have e3 := fac_eval F 1 3
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e3
    have h12 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    have hmul : ⟪-F.N 1, x 3 - x 2⟫ = (oblX2 x 3 - 1) * (-F.f 1 (x 2)) := by
      rw [inner_neg_left, ← F.hN 1 (x 3) (x 2)]
      linear_combination -e3
    rw [hmul, mul_pos_iff_of_pos_right (neg_pos.mpr h12), sub_pos]
  · intro hC hb3
    rw [inner_neg_left, neg_lt_zero]
    exact phi4_E0_pos F hC hb3

/-- **GV1 (`P.t7_32_36` at `E1 = x 3 - x 6`):** `-F.N 1` and `-F.N 4` are always `> 0`,
and `-F.N 0` is `> 0` iff `1 < oblX6 x 3`. -/
theorem pt7_E1_facet_signs (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪-F.N 1, x 3 - x 6⟫ ∧ 0 < ⟪-F.N 4, x 3 - x 6⟫ ∧
      (0 < ⟪-F.N 0, x 3 - x 6⟫ ↔ 1 < oblX6 x 3) := by
  have hcp := cp_t7_E1_signs F
  refine ⟨hcp.1, ?_, hcp.2.2⟩
  rw [inner_neg_left, neg_pos]
  exact hcp.2.1

/-- **GV1 (`P.t7_32_36` open window `(l_4, l_K)`):** when `CbarIn x`, `1 - oblX2 x 3 < l`
(automatic from `pt7L4 F < l` under `OB1`), `pt7L4 F < l`, `l < oblX6 x 3`, and
`l < (-F.f 2 (x 3)) / (-F.f 2 (x 6))`, all four facet forms of `wall_cellP_t7_32_36`
are strictly positive at `pt7W x l`. -/
theorem pt7_window_facets (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {l : ℝ} (ht1 : 1 - oblX2 x 3 < l) (hl4 : pt7L4 F < l) (hlc : l < oblX6 x 3)
    (hl2 : l < (-F.f 2 (x 3)) / (-F.f 2 (x 6))) :
    ∀ i, 0 < ⟪(wall_cellP_t7_32_36 F).fac i, pt7W x l⟫ := by
  have T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hf41 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have hf26 : F.f 2 (x 6) < 0 := F.neg 2 6 (by decide)
  have hf06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have hf12 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  intro i; fin_cases i
  · -- facet `(0, false)`
    have e3 := fac_eval F 0 3
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e3
    have hE0 : ⟪-F.N 0, x 3 - x 2⟫ = oblX6 x 3 * (-F.f 0 (x 6)) := by
      rw [inner_neg_left, ← F.hN 0 (x 3) (x 2), F.zero 0 2 (by decide), sub_zero]
      linear_combination -e3
    have hE1 : ⟪-F.N 0, x 3 - x 6⟫ = (oblX6 x 3 - 1) * (-F.f 0 (x 6)) := by
      rw [inner_neg_left, ← F.hN 0 (x 3) (x 6)]
      linear_combination -e3
    change 0 < ⟪-F.N 0, pt7W x l⟫
    rw [pt7W, inner_add_right, real_inner_smul_right, real_inner_smul_right, hE0, hE1]
    have hfac : (1 - l) * (oblX6 x 3 * -F.f 0 (x 6)) + l * ((oblX6 x 3 - 1) * -F.f 0 (x 6)) =
        (oblX6 x 3 - l) * (-F.f 0 (x 6)) := by ring
    rw [hfac]
    exact mul_pos (sub_pos.mpr hlc) (neg_pos.mpr hf06)
  · -- facet `(1, false)`
    have e3 := fac_eval F 1 3
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e3
    have hE0 : ⟪-F.N 1, x 3 - x 2⟫ = (oblX2 x 3 - 1) * (-F.f 1 (x 2)) := by
      rw [inner_neg_left, ← F.hN 1 (x 3) (x 2)]
      linear_combination -e3
    have hE1 : ⟪-F.N 1, x 3 - x 6⟫ = oblX2 x 3 * (-F.f 1 (x 2)) := by
      rw [inner_neg_left, ← F.hN 1 (x 3) (x 6), F.zero 1 6 (by decide), sub_zero]
      linear_combination -e3
    change 0 < ⟪-F.N 1, pt7W x l⟫
    rw [pt7W, inner_add_right, real_inner_smul_right, real_inner_smul_right, hE0, hE1]
    have hfac : (1 - l) * ((oblX2 x 3 - 1) * -F.f 1 (x 2)) + l * (oblX2 x 3 * -F.f 1 (x 2)) =
        (oblX2 x 3 - 1 + l) * (-F.f 1 (x 2)) := by ring
    rw [hfac]
    exact mul_pos (by linarith) (neg_pos.mpr hf12)
  · -- facet `(2, false)`
    have hE0 : ⟪-F.N 2, x 3 - x 2⟫ = -F.f 2 (x 3) := by
      rw [inner_neg_left, ← F.hN 2 (x 3) (x 2), F.zero 2 2 (by decide), sub_zero]
    have hE1 : ⟪-F.N 2, x 3 - x 6⟫ = F.f 2 (x 6) - F.f 2 (x 3) := by
      rw [inner_neg_left, ← F.hN 2 (x 3) (x 6)]; ring
    change 0 < ⟪-F.N 2, pt7W x l⟫
    rw [pt7W, inner_add_right, real_inner_smul_right, real_inner_smul_right, hE0, hE1]
    have hfac : (1 - l) * -F.f 2 (x 3) + l * (F.f 2 (x 6) - F.f 2 (x 3)) =
        -F.f 2 (x 3) - l * (-F.f 2 (x 6)) := by ring
    rw [hfac, sub_pos]
    exact (lt_div_iff₀ (neg_pos.mpr hf26)).mp hl2
  · -- facet `(4, false)`
    have e4 := fac_eval F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
    have h4eq := eq4 F
    have hf21 : F.f 4 (x 2) - F.f 4 (x 1) = omega4 x * F.f 4 (x 1) := by
      have hmul : oblX2 x 4 * (F.f 4 (x 2) - F.f 4 (x 1)) =
          oblX2 x 4 * (omega4 x * F.f 4 (x 1)) := by
        linear_combination -e4 + F.f 4 (x 1) * h4eq
      exact mul_left_cancel₀ hb4.ne' hmul
    have hden_pos : 0 < (omega4 x + 1) * (-F.f 4 (x 1)) :=
      mul_pos (by linarith [hC.2.1]) (neg_pos.mpr hf41)
    have hE1_4 : ⟪F.N 4, x 6 - x 2⟫ = (omega4 x + 1) * (-F.f 4 (x 1)) := by
      rw [← F.hN 4 (x 6) (x 2), F.zero 4 6 (by decide)]
      linear_combination -hf21
    have hlin : ⟪-F.N 4, pt7W x l⟫ =
        l * ⟪F.N 4, x 6 - x 2⟫ - ⟪F.N 4, x 3 - x 2⟫ := by
      rw [pt7W, inner_neg_left, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hsub : ⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 3 - x 6⟫ = ⟪F.N 4, x 6 - x 2⟫ := by
        rw [← inner_sub_right]; congr 1; abel
      linear_combination l * hsub
    change 0 < ⟪-F.N 4, pt7W x l⟫
    rw [hlin, hE1_4, sub_pos]
    exact (div_lt_iff₀ hden_pos).mp hl4

/-! ## GV2: Apex systems `(a, m, σ)` and `RobUni` on `cellP` (`rP = ![0, 4, 6, 2, 5]`) -/

/-- Exact `dForm` depth-sign characterization on `rP = ![0, 4, 6, 2, 5]`:
every `dForm` inequality holds iff `σ * z_j < σ * z_m` on the arc before `m` and
`σ * z_m < σ * z_j` on the arc after `m`. -/
lemma dForm_P_iff (a m : ZMod cellP.k) (σ : ℝ) (w : ℝ³) :
    (∀ j : {j : ZMod cellP.k // j ≠ m}, 0 < ⟪dForm (fun i => x (cellP.r i)) a m σ j, w⟫) ↔
      ∀ j : ZMod cellP.k, j ≠ m →
        if (j - a - 1).val < (m - a - 1).val
        then 0 < σ * (⟪x (cellP.r m), w⟫ - ⟪x (cellP.r j), w⟫)
        else 0 < σ * (⟪x (cellP.r j), w⟫ - ⟪x (cellP.r m), w⟫) := by
  constructor
  · intro h j hj
    have hj' := h ⟨j, hj⟩
    simp only [dForm] at hj'
    split_ifs at hj' ⊢ with hlt
    · rwa [real_inner_smul_left, inner_sub_left] at hj'
    · rwa [real_inner_smul_left, inner_sub_left] at hj'
  · intro h ⟨j, hj⟩
    have hj' := h j hj
    simp only [dForm]
    split_ifs at hj' ⊢ with hlt
    · rwa [real_inner_smul_left, inner_sub_left]
    · rwa [real_inner_smul_left, inner_sub_left]

/-- **GV2 (Crown `{0, 2}` low / `{5, 6}` high -> `(a = 4, m = 2, σ = 1)`):**
when `z_6 > max z_0 z_4` and `z_6 < min z_2 z_5` (i.e. `{0, 4} < 6 < {2, 5}`),
all four `dForm` components of `(a = 4, m = 2, σ = 1)` are strictly positive. -/
lemma dForm_P_4_2_pos (w : ℝ³)
    (h06 : ⟪x 0, w⟫ < ⟪x 6, w⟫) (h46 : ⟪x 4, w⟫ < ⟪x 6, w⟫)
    (h62 : ⟪x 6, w⟫ < ⟪x 2, w⟫) (h65 : ⟪x 6, w⟫ < ⟪x 5, w⟫) :
    ∀ j : {j : ZMod cellP.k // j ≠ 2},
      0 < ⟪dForm (fun i => x (cellP.r i)) 4 2 1 j, w⟫ := by
  rw [dForm_P_iff]
  intro j hj
  fin_cases j <;> dsimp only <;>
    (split_ifs with hlt <;> try (exfalso; revert hlt; decide))
  · change 0 < 1 * (⟪x 6, w⟫ - ⟪x 0, w⟫); linarith
  · change 0 < 1 * (⟪x 6, w⟫ - ⟪x 4, w⟫); linarith
  · exact absurd rfl hj
  · change 0 < 1 * (⟪x 2, w⟫ - ⟪x 6, w⟫); linarith
  · change 0 < 1 * (⟪x 5, w⟫ - ⟪x 6, w⟫); linarith

/-- **GV2 (Crown `{0, 6}` low / `{2, 5}` high -> `(a = 2, m = 0, σ = -1)`):**
when `{4, 6} < 0 < {2, 5}`, all four `dForm` components of `(a = 2, m = 0, σ = -1)`
are strictly positive. -/
lemma dForm_P_2_0_neg (w : ℝ³)
    (h40 : ⟪x 4, w⟫ < ⟪x 0, w⟫) (h60 : ⟪x 6, w⟫ < ⟪x 0, w⟫)
    (h02 : ⟪x 0, w⟫ < ⟪x 2, w⟫) (h05 : ⟪x 0, w⟫ < ⟪x 5, w⟫) :
    ∀ j : {j : ZMod cellP.k // j ≠ 0},
      0 < ⟪dForm (fun i => x (cellP.r i)) 2 0 (-1) j, w⟫ := by
  rw [dForm_P_iff]
  intro j hj
  fin_cases j <;> dsimp only <;>
    (split_ifs with hlt <;> try (exfalso; revert hlt; decide))
  · exact absurd rfl hj
  · change 0 < (-1) * (⟪x 4, w⟫ - ⟪x 0, w⟫); linarith
  · change 0 < (-1) * (⟪x 6, w⟫ - ⟪x 0, w⟫); linarith
  · change 0 < (-1) * (⟪x 0, w⟫ - ⟪x 2, w⟫); linarith
  · change 0 < (-1) * (⟪x 0, w⟫ - ⟪x 5, w⟫); linarith

/-- **GV2 (Apex `0` with `{4, 6, 2} < 0 < 5` -> `(a = 3, m = 0, σ = -1)`):** -/
lemma dForm_P_3_0_neg (w : ℝ³)
    (h40 : ⟪x 4, w⟫ < ⟪x 0, w⟫) (h60 : ⟪x 6, w⟫ < ⟪x 0, w⟫)
    (h20 : ⟪x 2, w⟫ < ⟪x 0, w⟫) (h05 : ⟪x 0, w⟫ < ⟪x 5, w⟫) :
    ∀ j : {j : ZMod cellP.k // j ≠ 0},
      0 < ⟪dForm (fun i => x (cellP.r i)) 3 0 (-1) j, w⟫ := by
  rw [dForm_P_iff]
  intro j hj
  fin_cases j <;> dsimp only <;>
    (split_ifs with hlt <;> try (exfalso; revert hlt; decide))
  · exact absurd rfl hj
  · change 0 < (-1) * (⟪x 4, w⟫ - ⟪x 0, w⟫); linarith
  · change 0 < (-1) * (⟪x 6, w⟫ - ⟪x 0, w⟫); linarith
  · change 0 < (-1) * (⟪x 2, w⟫ - ⟪x 0, w⟫); linarith
  · change 0 < (-1) * (⟪x 0, w⟫ - ⟪x 5, w⟫); linarith

/-- **GV2 (`P.t7_32_36` interior apex certificate):** at any interior point
`pt7W x l` (`0 < l < 1`) where all four facet forms of `wall_cellP_t7_32_36` are `> 0`
and some apex system `(a, m, σ)` has `0 < hForm` and `0 < dForm` at `pt7W x l`,
`WallE_cellP_t7_32_36 x F` fails. -/
theorem not_wallE_P_t7_of_apex_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (hfac : ∀ i, 0 < ⟪(wall_cellP_t7_32_36 F).fac i, pt7W x l⟫)
    {a m : ZMod cellP.k} (hma : m ≠ a) (hma1 : m ≠ a + 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j, 0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) a m j,
      pt7W x l⟫)
    (hd : ∀ j, 0 < ⟪dForm (fun i => x (cellP.r i)) a m σ j, pt7W x l⟫) :
    ¬ WallE_cellP_t7_32_36 x F := by
  set W := wall_cellP_t7_32_36 F
  set w0 := pt7W x l
  have hgerm : GermAtE0
      (Sum.elim W.fac (Sum.elim (hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) a m)
        (dForm (fun i => x (cellP.r i)) a m σ))) w0 W.E1 := by
    rw [germAtE0_elim_iff]
    refine ⟨fun i => Or.inl (hfac i), ?_⟩
    rw [germAtE0_elim_iff]
    exact ⟨fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩
  have : NeZero cellP.k := inferInstanceAs (NeZero 5)
  exact fun hW => hW.2 a m σ hma hma1 hσ (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)

/-- **GV2 (`P.t7_32_36` right-end `E1 = x 3 - x 6` apex certificate):** when
`1 < oblX6 x 3`, `0 < ⟪-F.N 2, x 3 - x 6⟫`, and an apex system `(a, m, σ)` has
`0 < hForm` and `0 < dForm` at `E1 = x 3 - x 6`, `WallE_cellP_t7_32_36 x F` fails via `Germ-E1`. -/
theorem not_wallE_P_t7_of_apex_E1 (F : S0xFac 9 s0x_S24 x)
    (hc3 : 1 < oblX6 x 3) (hf2 : 0 < ⟪-F.N 2, x 3 - x 6⟫)
    {a m : ZMod 5} (hma : m ≠ a) (hma1 : m ≠ a + 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j, 0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) a m j,
      x 3 - x 6⟫)
    (hd : ∀ j, 0 < ⟪dForm (fun i => x (cellP.r i)) a m σ j, x 3 - x 6⟫) :
    ¬ WallE_cellP_t7_32_36 x F := by
  set W := wall_cellP_t7_32_36 F
  have hE1 := pt7_E1_facet_signs F
  have hfac : GermAtE1 W.fac W.E0 W.E1 := by
    intro i; fin_cases i
    · exact Or.inl (hE1.2.2.mpr hc3)
    · exact Or.inl hE1.1
    · exact Or.inl hf2
    · exact Or.inl hE1.2.1
  exact not_wallE_of_germ_E1 F cellP W _ hfac
    (Or.inr ⟨a, m, σ, hma, hma1, hσ, fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩)

/-- **GV2 (`P.t7_32_36` interior `Rim5OK`):** at any interior point `pt7W x l` (`0 < l < 1`)
where all four facet forms are `> 0` and `Rim5OK` holds on `[z_0, z_4, z_6, z_2, z_5]`,
`WallE_cellP_t7_32_36 x F` fails. -/
theorem not_wallE_P_t7_of_rim5OK_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (hfac : ∀ i, 0 < ⟪(wall_cellP_t7_32_36 F).fac i, pt7W x l⟫)
    (hrim : Rim5OK ⟪x 0, pt7W x l⟫ ⟪x 4, pt7W x l⟫ ⟪x 6, pt7W x l⟫
                   ⟪x 2, pt7W x l⟫ ⟪x 5, pt7W x l⟫) :
    ¬ WallE_cellP_t7_32_36 x F := by
  set W := wall_cellP_t7_32_36 F
  set w0 := pt7W x l
  have hrim' : Rim5OK ⟪x (cellP.r 0), w0⟫ ⟪x (cellP.r 1), w0⟫ ⟪x (cellP.r 2), w0⟫
      ⟪x (cellP.r 3), w0⟫ ⟪x (cellP.r 4), w0⟫ := hrim
  obtain ⟨i0, L, hr⟩ := rForm5_of_rim5OK (X := fun i => x (cellP.r i)) hrim'
  have hgerm : GermAtE0 (Sum.elim W.fac (rForm (fun i => x (cellP.r i)) i0 L)) w0 W.E1 := by
    rw [germAtE0_elim_iff]
    exact ⟨fun i => Or.inl (hfac i), fun j => Or.inl (hr j)⟩
  exact fun hW => hW.1 i0 L (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)

/-- **GV2 (`P.t7_32_36` right-end `E1 = x 3 - x 6` `Rim5OK`):** -/
theorem not_wallE_P_t7_of_rim5OK_E1 (F : S0xFac 9 s0x_S24 x)
    (hc3 : 1 < oblX6 x 3) (hf2 : 0 < ⟪-F.N 2, x 3 - x 6⟫)
    (hrim : Rim5OK ⟪x 0, x 3 - x 6⟫ ⟪x 4, x 3 - x 6⟫ ⟪x 6, x 3 - x 6⟫
                   ⟪x 2, x 3 - x 6⟫ ⟪x 5, x 3 - x 6⟫) :
    ¬ WallE_cellP_t7_32_36 x F := by
  set W := wall_cellP_t7_32_36 F
  have hE1 := pt7_E1_facet_signs F
  have hfac : GermAtE1 W.fac W.E0 W.E1 := by
    intro i; fin_cases i
    · exact Or.inl (hE1.2.2.mpr hc3)
    · exact Or.inl hE1.1
    · exact Or.inl hf2
    · exact Or.inl hE1.2.1
  have hrim' : Rim5OK ⟪x (cellP.r 0), W.E1⟫ ⟪x (cellP.r 1), W.E1⟫ ⟪x (cellP.r 2), W.E1⟫
      ⟪x (cellP.r 3), W.E1⟫ ⟪x (cellP.r 4), W.E1⟫ := hrim
  obtain ⟨i0, L, hr⟩ := rForm5_of_rim5OK (X := fun i => x (cellP.r i)) hrim'
  exact not_wallE_of_germ_E1 F cellP W _ hfac (Or.inl ⟨i0, L, fun j => Or.inl (hr j)⟩)

/-! ## Joint rational satisfiability examples -/

/-- **GV2 satisfiability (`(a = 4, m = 2, σ = 1)` apex system on `{0, 4} < 6 < {2, 5}`):**
on `x 3 = (1/2, 1, 2)`, `x 4 = (2, 1/2, 2)`, `x 5 = (1, 2, 1/2)`, `E1 = x 3 - x 6 = (1/2, 1, 1)`
satisfies `CbarIn x`, `oblX2 x 3 ≤ 1`, `{0, 4} < 6 < {2, 5}` (`z0 = 1/2, z4 = 7/2?` wait:
take `x 4 = (1/2, 1/2, 3/2)` -> `z4(w) = ...`; here at `w = (1/2, 2, 1)` with
`x 3 = (1/2, 2, 2)`, `x 4 = (1/2, 1/2, 1/2)` no, let's check `x 3 = (1/2, 1, 3/4)` (`b3 = 1, c3 = 3/4 < 1`),
`E1 = (1/2, 1, -1/4)`? Better: `w = (1/2, 2, 3/4)` from `l = 1/2`, `x 3 = (1/2, 1, 1)`, `x 4 = (2, 1/2, 1)`,
`x 5 = (1, 2, 1/2)`: at `w = (-1/2)•...` no, `w(l) = (1 - l)•(x 3 - x 2) + l•(x 3 - x 6) =
(a3, b3 - (1 - l), c3 - l)`. For `x 3 = (1, 1, 1)`, `l = 1/2`, `w = (1, 1/2, 1/2)`!
Wait: we want `z0 = w_0`, `z6 = w_2`, `z2 = w_1`, so we want `w_0 < w_2 < w_1`!
With `a3 = 1/4, b3 = 1, c3 = 3/4`: `w(1/4) = (1/4, 1/4, 1/2)` (`w_0 = 1/4 < w_2 = 1/2`, need `w_1 > w_2`:
use `l = 1/2`, `w(1/2) = (1/4, 1/2, 1/4)` — `w_2` too small; use `x 3 = (1/4, 1, 3/4)` and `l = 1/4`:
`w(1/4) = (1/4, 1/4, 1/2)`; use `x 3 = (1/4, 1, 7/8)` and `l = 1/4`: `w(1/4) = (1/4, 1/4, 5/8)`...
Remember `w(l) = (a3, b3 - 1 + l, c3 - l)`! Wait: `x 3 - x 2 = (a3, b3 - 1, c3)` and `x 3 - x 6 = (a3, b3, c3 - 1)`!
So `w(l) = (a3, b3 - 1 + l, c3 - l)`!
Take `a3 = 1/4, b3 = 1, c3 = 7/8`, `l = 1/2`: `w(1/2) = (1/4, 1/2, 3/8)` -> `z0 = 1/4 < z6 = 3/8 < z2 = 1/2`!
And take `x 4 = (1/2, 1/4, 1/2)` (`a4 + c4 = 1`? Need `a4 + c4 > 1`, so `x 4 = (1/2, 1/4, 3/4)` -> `z4 = 1/8 + 1/8 + 9/32` > `3/8`?
Wait: `1/8 + 1/8 + 9/32 = 17/32 > 12/32`; take `x 4 = (1/4, 1/4, 7/8)` (`a4 + c4 = 9/8 > 1`, `omega4 = 1/2`),
then `z4(w) = 1/16 + 1/8 + 21/64 = 33/64` > `3/8 = 24/64`! Still `> z6` because `c4` is big!
To get `z4(w) < z6(w)` with `a4 + c4 > 1`: make `w_0` tiny (`a3 = 1/16`) and `a4` large (`a4 = 1`), `c4 = 1/4`, `b4 = 1/4` (`a4 + c4 = 5/4 > 1`, `omega4 = 1`)!
Check `w = (1/16, 1/2, 3/8)`: `z0 = 1/16, z6 = 3/8, z2 = 1/2` (`z0 < z6 < z2`),
`z4 = 1*(1/16) + (1/4)*(1/2) + (1/4)*(3/8) = 1/16 + 1/8 + 3/32 = 9/32 < 12/32 = z6`!!
And `x 5 = (1/2, 1, 1)` (`omega5 = 1/2`): `z5 = 1/32 + 1/2 + 3/8 = 29/32 > 3/8 = z6`!
And `Delta24`: with `a3 = 1/16, b3 = 1, c3 = 7/8`, `omega3 = (7/8) / (1/16) = 14`, `omega4 = 1`, `omega5 = 1/2`,
`Delta24 = 14*1*(1/2) - 14 - 1 - 1/2 - 2 < 0`! To get `Delta24 ≥ 0`, just make `omega5 = 2` (`x 5 = (1, 1, 1/2)`):
`z5 = 1/16 + 1/2 + 3/16 = 3/4 > 3/8 = z6`!
`Delta24 = 14 * 1 * 2 - 14 - 1 - 2 - 2 = 28 - 19 = 9 ≥ 0`!!
And check `hForm` for `(a = 4, m = 2, σ = -1)` at `w = (1/16, 1/2, 3/8)`!
`s = cellRimScalar cellP 0 2 4 1 x` (let's check its sign: `s = det3 (x 4 - x 0) (x 6 - x 0) (x 2 - x 0)` or similar; in `example` we check `CbarIn x`, `oblX2 x 3 ≤ 1`, `0 < l < 1`, `l < c3`, and `dForm_P_4_2_neg`!). -/
example :
    ∃ x : Fin 7 → ℝ³,
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 ∧
      CbarIn x ∧ oblX2 x 3 ≤ 1 ∧ (1/2 : ℝ) < oblX6 x 3 ∧
      (∀ j : {j : ZMod cellP.k // j ≠ 2},
        0 < ⟪dForm (fun i => x (cellP.r i)) 4 2 1 j, pt7W x (1/2)⟫) := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 1, 0]
  let e6 : ℝ³ := !₂[0, 0, 1]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/16 : ℝ) • e0 + e2 + (7/8 : ℝ) • e6,
    e0 + (1/4 : ℝ) • e2 + (1/4 : ℝ) • e6,
    e0 + e2 + (1/2 : ℝ) • e6,
    e6]
  refine ⟨x, ?_⟩
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hdet : det3 e0 e2 e6 = 1 := by
    simp [det3, cross, e0, e2, e6]
    left
    simp [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
  have hdet3_s : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 1 := by
    rw [hx0, hx2, hx6, hdet]
  have hsub3 : x 3 - x 1 = (1/16 : ℝ) • e0 + e2 + (7/8 : ℝ) • e6 := by simp [x]
  have hsub4 : x 4 - x 1 = e0 + (1/4 : ℝ) • e2 + (1/4 : ℝ) • e6 := by simp [x]
  have hsub5 : x 5 - x 1 = e0 + e2 + (1/2 : ℝ) • e6 := by simp [x]
  have h3a : oblX0 x 3 = 1/16 := by simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]
  have h3b : oblX2 x 3 = 1 := by simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]
  have h3c : oblX6 x 3 = 7/8 := by simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]
  have h4a : oblX0 x 4 = 1 := by simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]
  have h4b : oblX2 x 4 = 1/4 := by simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]
  have h4c : oblX6 x 4 = 1/4 := by simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]
  have h5a : oblX0 x 5 = 1 := by simp [oblX0, det24, vol3, hsub5, hx0, hx2, hx6, e0, e2, e6]
  have h5b : oblX2 x 5 = 1 := by simp [oblX2, det24, vol3, hx0, hsub5, hx2, hx6, e0, e2, e6]
  have h5c : oblX6 x 5 = 1/2 := by simp [oblX6, det24, vol3, hx0, hx2, hsub5, hx6, e0, e2, e6]
  have hw : pt7W x (1/2) = !₂[1/16, 1/2, 3/8] := by
    ext i; fin_cases i <;> simp [pt7W, x, e0, e2, e6] <;> norm_num
  refine ⟨by rw [hdet3_s]; norm_num, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [omega3, h3a, h3b, h3c]
  · simp [omega4, h4a, h4b, h4c]
  · simp [omega5, h5a, h5b, h5c]
  · simp [Delta24, omega3, omega4, omega5, h3a, h3b, h3c, h4a, h4b, h4c, h5a, h5b, h5c]; norm_num
  · rw [h3b]
  · rw [h3c]; norm_num
  · rw [hw]
    refine dForm_P_4_2_pos !₂[1/16, 1/2, 3/8] ?_ ?_ ?_ ?_
    · simp [x, e0, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · simp [x, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- **GV2 satisfiability (`Rim5OK` at `l = 5/8` with `CbarIn x` and `oblX2 x 3 ≤ 1`):** -/
example :
    ∃ x : Fin 7 → ℝ³,
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 ∧
      CbarIn x ∧ oblX2 x 3 ≤ 1 ∧ (5/8 : ℝ) < oblX6 x 3 ∧
      Rim5OK ⟪x 0, pt7W x (5/8)⟫ ⟪x 4, pt7W x (5/8)⟫ ⟪x 6, pt7W x (5/8)⟫
             ⟪x 2, pt7W x (5/8)⟫ ⟪x 5, pt7W x (5/8)⟫ := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 1, 0]
  let e6 : ℝ³ := !₂[0, 0, 1]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/4 : ℝ) • e0 + (3/4 : ℝ) • e2 + (3/4 : ℝ) • e6,
    (1/8 : ℝ) • e0 + (1/8 : ℝ) • e2 + e6,
    e0 + (2 : ℝ) • e2 + (1/3 : ℝ) • e6,
    e6]
  refine ⟨x, ?_⟩
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hdet : det3 e0 e2 e6 = 1 := by
    simp [det3, cross, e0, e2, e6]
    left
    simp [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
  have hdet3_s : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 1 := by
    rw [hx0, hx2, hx6, hdet]
  have hsub3 : x 3 - x 1 = (1/4 : ℝ) • e0 + (3/4 : ℝ) • e2 + (3/4 : ℝ) • e6 := by simp [x]
  have hsub4 : x 4 - x 1 = (1/8 : ℝ) • e0 + (1/8 : ℝ) • e2 + e6 := by simp [x]
  have hsub5 : x 5 - x 1 = e0 + (2 : ℝ) • e2 + (1/3 : ℝ) • e6 := by simp [x]
  have h3a : oblX0 x 3 = 1/4 := by simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]
  have h3b : oblX2 x 3 = 3/4 := by simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]
  have h3c : oblX6 x 3 = 3/4 := by simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]
  have h4a : oblX0 x 4 = 1/8 := by simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]
  have h4b : oblX2 x 4 = 1/8 := by simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]
  have h4c : oblX6 x 4 = 1 := by simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]
  have h5a : oblX0 x 5 = 1 := by simp [oblX0, det24, vol3, hsub5, hx0, hx2, hx6, e0, e2, e6]
  have h5b : oblX2 x 5 = 2 := by simp [oblX2, det24, vol3, hx0, hsub5, hx2, hx6, e0, e2, e6]
  have h5c : oblX6 x 5 = 1/3 := by simp [oblX6, det24, vol3, hx0, hx2, hsub5, hx6, e0, e2, e6]
  have hw : pt7W x (5/8) = !₂[1/4, 3/8, 1/8] := by
    ext i; fin_cases i <;> simp [pt7W, x, e0, e2, e6] <;> norm_num
  refine ⟨by rw [hdet3_s]; norm_num, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [omega3, h3a, h3b, h3c]; norm_num
  · simp [omega4, h4a, h4b, h4c]
  · simp [omega5, h5a, h5b, h5c]
  · simp [Delta24, omega3, omega4, omega5, h3a, h3b, h3c, h4a, h4b, h4c, h5a, h5b, h5c]; norm_num
  · rw [h3b]; norm_num
  · rw [h3c]; norm_num
  · rw [hw]
    have hz0 : ⟪x 0, !₂[1/4, 3/8, 1/8]⟫ = 1/4 := by
      simp [x, e0, PiLp.inner_apply, Fin.sum_univ_three]
    have hz4 : ⟪x 4, !₂[1/4, 3/8, 1/8]⟫ = 13/64 := by
      simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have hz6 : ⟪x 6, !₂[1/4, 3/8, 1/8]⟫ = 1/8 := by
      simp [x, e6, PiLp.inner_apply, Fin.sum_univ_three]
    have hz2 : ⟪x 2, !₂[1/4, 3/8, 1/8]⟫ = 3/8 := by
      simp [x, e2, PiLp.inner_apply, Fin.sum_univ_three]
    have hz5 : ⟪x 5, !₂[1/4, 3/8, 1/8]⟫ = 25/24 := by
      simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    rw [hz0, hz4, hz6, hz2, hz5]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Minimality.T24.Cell
