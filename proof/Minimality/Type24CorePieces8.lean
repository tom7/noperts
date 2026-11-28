module

public import Minimality.Type24CorePieces7

/-!
# Type 24 Core Pieces 8 (Task GR)

Referee formalization of Carbon A93 (`P1Z-NoDoubleZero`, `P126-LevelChord`,
`Fact P-Auto`, `P.t5_21_61` endpoint germs, `Cp236-TwoEnd`, and `0536.t4_40_46`)
plus the minimal extension `CoreWallE3` of `CoreWallE''`.

## Main results

- `CoreWallE3` / `coreWallE3_of_allWallE2S` / `openOB1_of_coreCover3`:
  extends `CoreWallE''` with `WallE_cellA2_t5_12_62`, `WallE_cellB0_t5_21_61`,
  `WallE_cellA0_t5_21_61`, and `WallE_cell0536_t4_40_46`.
- **GR1 (`P1Z-NoDoubleZero` & `P1Z-SpanBreak`):**
  `p1z_no_double_zero`, `p1z_span_break`, `not_wallE_A2t5_of_P1Z_tie50`,
  `not_wallE_A2t5_of_P1Z_tie53`, and `not_coreWallE3_of_P1Z` (requiring only
  `CbarIn x` and the `P1-Z` facet hypotheses, with zero tie-exclusion hypotheses).
- **GR2 (`P.t5_21_61` — `Fact P-Auto`, `Theorem P126-LevelChord`, and Endpoint Germs):**
  `fact_P_auto`, `not_wallE_P_t5_of_levelChord`, `not_coreWallE3_of_P_t5_levelChord`,
  `not_wallE_P_t5_of_rim5OK_germ`, and `not_wallE_P_t5_of_apex_germ`.
- **GR3 (`Cp236-TwoEnd` & `0536.t4_40_46`):**
  `rForm4_of_non_crown`, `not_wallE_Cp_t7_of_non_crown`,
  `not_wallE_Cp_t7_of_levelChord`, `not_coreWallE3_of_Cp_t7_levelChord`, and
  `not_wallE_0536_t4_of_non_crown`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt
open Minimality.T24.TwoCone

variable {x : Fin 7 → ℝ³}

/-! ## Extension `CoreWallE3` -/

/-- Extended 29-wall core on `(x, F)`: `CoreWallE1''` plus `WallE_cellA2_t5_12_62`,
`WallE_cellB0_t5_21_61`, `WallE_cellA0_t5_21_61`, and `WallE_cell0536_t4_40_46`. -/
def CoreWallE1_3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  CoreWallE1'' x F ∧
  WallE_cellA2_t5_12_62 x F ∧
  WallE_cellB0_t5_21_61 x F ∧
  WallE_cellA0_t5_21_61 x F ∧
  WallE_cell0536_t4_40_46 x F

/-- Extended 58-item core on `(x, F)` and its `π_24` twin. -/
def CoreWallE3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  CoreWallE1_3 x F ∧ CoreWallE1_3 (x ∘ Sym.pi24) (Sym.sym24 F)

private lemma wallE_A2t5_12_62_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cellA2_t5_12_62 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma wallE_A0t5_21_61_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cellA0_t5_21_61 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma wallE_B0t5_21_61_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cellB0_t5_21_61 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma wallE_0536t4_40_46_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cell0536_t4_40_46 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Projection from the 1,023-wall `AllWallE2S` to `CoreWallE3`. -/
theorem coreWallE3_of_allWallE2S {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE2S x F) : CoreWallE3 x F :=
  let h12 := (allWallE2S_iff x F).1 h
  let hc := coreWallE''_of_allWallE2S h
  ⟨⟨hc.1, wallE_A2t5_12_62_of_allWallE h12.1.1, wallE_B0t5_21_61_of_allWallE h12.1.1,
      wallE_A0t5_21_61_of_allWallE h12.1.1, wallE_0536t4_40_46_of_allWallE h12.1.1⟩,
   ⟨hc.2, wallE_A2t5_12_62_of_allWallE h12.2.1, wallE_B0t5_21_61_of_allWallE h12.2.1,
      wallE_A0t5_21_61_of_allWallE h12.2.1, wallE_0536t4_40_46_of_allWallE h12.2.1⟩⟩

/-- Extended `[OPEN]` core cover using `CoreWallE3`. -/
def CoreCover3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → ¬ CoreWallE3 x F

theorem cellCoverEmptyAll2T_of_coreCover3 (h : CoreCover3) : CellCoverEmptyAll2T :=
  fun x F hC hO h2S => h x F hC hO (coreWallE3_of_allWallE2S h2S)

theorem openOB1_of_coreCover3 (h : CoreCover3) : OpenOB1 :=
  openOB1_of_cellCoverEmptyAll2T (cellCoverEmptyAll2T_of_coreCover3 h)

/-! ## Helper: interior rise / fall from direction `E1 - E0` -/

private lemma segLet_of_interior_rise_dir {ι : Type*} [Fintype ι] (n : ι → ℝ³) (E0 E1 : ℝ³)
    {l0 : ℝ} (hl0 : 0 < l0) (hl1 : l0 < 1)
    (h : ∀ i, 0 < ⟪n i, (1 - l0) • E0 + l0 • E1⟫ ∨
      (⟪n i, (1 - l0) • E0 + l0 • E1⟫ = 0 ∧ 0 < ⟪n i, E1 - E0⟫)) :
    SegLet n E0 E1 := by
  refine segLet_of_interior_rise n E0 E1 hl0 hl1 (fun i => ?_)
  rcases h i with hp | ⟨hz, hd⟩
  · exact Or.inl hp
  · refine Or.inr ⟨hz, ?_⟩
    have h1 : ⟪n i, E1⟫ - ⟪n i, E0⟫ = ⟪n i, E1 - E0⟫ := (inner_sub_right (n i) E1 E0).symm
    have h0 : (1 - l0) * ⟪n i, E0⟫ + l0 * ⟪n i, E1⟫ = 0 := by
      simpa only [inner_add_right, real_inner_smul_right] using hz
    have hE1 : ⟪n i, E1⟫ = (1 - l0) * ⟪n i, E1 - E0⟫ := by
      linear_combination h0 + (1 - l0) * h1
    rw [hE1]; exact mul_pos (sub_pos.mpr hl1) hd

private lemma segLet_of_interior_fall_dir {ι : Type*} [Fintype ι] (n : ι → ℝ³) (E0 E1 : ℝ³)
    {l0 : ℝ} (hl0 : 0 < l0) (hl1 : l0 < 1)
    (h : ∀ i, 0 < ⟪n i, (1 - l0) • E0 + l0 • E1⟫ ∨
      (⟪n i, (1 - l0) • E0 + l0 • E1⟫ = 0 ∧ 0 < ⟪n i, -(E1 - E0)⟫)) :
    SegLet n E0 E1 := by
  refine segLet_of_interior_fall n E0 E1 hl0 hl1 (fun i => ?_)
  rcases h i with hp | ⟨hz, hd⟩
  · exact Or.inl hp
  · refine Or.inr ⟨hz, ?_⟩
    have h1 : -(⟪n i, E1⟫ - ⟪n i, E0⟫) = ⟪n i, -(E1 - E0)⟫ := by
      rw [inner_neg_right, inner_sub_right]
    have h0 : (1 - l0) * ⟪n i, E0⟫ + l0 * ⟪n i, E1⟫ = 0 := by
      simpa only [inner_add_right, real_inner_smul_right] using hz
    have hE0 : ⟪n i, E0⟫ = l0 * ⟪n i, -(E1 - E0)⟫ := by
      linear_combination h0 + l0 * h1
    rw [hE0]; exact mul_pos hl0 hd

/-! ## GR1: `P1Z-NoDoubleZero` and `P1Z-SpanBreak` -/

private lemma z6_pos_E1_of_hbc (F : S0xFac 9 s0x_S24 x)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0) :
    0 < ⟪x 6 - x 1, x 6 - x 2⟫ := by
  have hx61 : x 6 - x 1 ≠ 0 := by
    intro h0
    have h61 : x 6 = x 1 := sub_eq_zero.mp h0
    have hf06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    rw [h61, F.zero 0 1 (by decide)] at hf06
    exact lt_irrefl 0 hf06
  have hpos : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.mpr hx61
  rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right]
  linarith [real_inner_comm (x 2 - x 1) (x 6 - x 1)]

/-- **GR1 (`Lemma P1Z-NoDoubleZero`):** under `t0_nB x ≤ t0_nC x`, `z_0(E1) < 0 < z_6(E1)`
at `E1 = x 6 - x 2`, `d_0(E1) = 0` and `d_1(E1) = 0` cannot both hold. -/
theorem p1z_no_double_zero (F : S0xFac 9 s0x_S24 x) (hnBC : t0_nB x ≤ t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0) :
    ⟪x 5 - x 1, x 6 - x 2⟫ ≠ ⟪x 0 - x 1, x 6 - x 2⟫ ∨
    ⟪x 5 - x 1, x 6 - x 2⟫ ≠ ⟪x 3 - x 1, x 6 - x 2⟫ := by
  by_contra h
  push Not at h
  obtain ⟨h50, h53⟩ := h
  have hz0 : ⟪x 0 - x 1, x 6 - x 2⟫ < 0 := by
    rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right]; linarith
  have hz6 : 0 < ⟪x 6 - x 1, x 6 - x 2⟫ := z6_pos_E1_of_hbc F hbc
  have hfd := e1_frontDiag_depth F hnBC
  have hmax : max ⟪x 0 - x 1, x 6 - x 2⟫ ⟪x 3 - x 1, x 6 - x 2⟫ = ⟪x 0 - x 1, x 6 - x 2⟫ := by
    rw [← h53, h50, max_self]
  have hmin : min ⟪x 5 - x 1, x 6 - x 2⟫ ⟪x 6 - x 1, x 6 - x 2⟫ = ⟪x 0 - x 1, x 6 - x 2⟫ := by
    rw [h50]; exact min_eq_left (by linarith)
  linarith

private lemma lagrange_det3_basis (e0 e2 e6 v : ℝ³) :
    Split.det3 e0 e2 e6 • v =
      ⟪v, e0⟫ • cross e2 e6 + ⟪v, e2⟫ • cross e6 e0 +
        ⟪v, e6⟫ • cross e0 e2 := by
  ext i
  fin_cases i <;>
    simp [Split.det3, cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- **GR1 (`Lemma P1Z-SpanBreak`):** under `CbarIn x` and `F : S0xFac 9 s0x_S24 x`,
`{x 6 - x 2, x 3 - x 2, x 1 - x 2}` spans `ℝ³`. -/
theorem p1z_span_break (F : S0xFac 9 s0x_S24 x) {v : ℝ³}
    (h1 : ⟪v, x 6 - x 2⟫ = 0) (h2 : ⟪v, x 3 - x 2⟫ = 0) (h3 : ⟪v, x 1 - x 2⟫ = 0) :
    v = 0 := by
  have hv2 : ⟪v, x 2 - x 1⟫ = 0 := by
    rw [show x 2 - x 1 = -(x 1 - x 2) by abel, inner_neg_right, h3, neg_zero]
  have hv6 : ⟪v, x 6 - x 1⟫ = 0 := by
    rw [show x 6 - x 1 = (x 6 - x 2) + (x 2 - x 1) by abel, inner_add_right, h1, hv2, add_zero]
  have hv3 : ⟪v, x 3 - x 1⟫ = 0 := by
    rw [show x 3 - x 1 = (x 3 - x 2) + (x 2 - x 1) by abel, inner_add_right, h2, hv2, add_zero]
  have T := type24OfFac F
  have hdec := T.rep 3
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hdec' : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) +
      oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [hdec]; abel
  have hinner3 : ⟪v, x 3 - x 1⟫ = oblX0 x 3 * ⟪v, x 0 - x 1⟫ +
      oblX2 x 3 * ⟪v, x 2 - x 1⟫ + oblX6 x 3 * ⟪v, x 6 - x 1⟫ := by
    conv_lhs => rw [hdec']
    simp only [inner_add_right, real_inner_smul_right]
  rw [hv3, hv2, hv6, mul_zero, add_zero, mul_zero, add_zero] at hinner3
  have hv0 : ⟪v, x 0 - x 1⟫ = 0 :=
    (mul_eq_zero.mp hinner3.symm).resolve_left ha3.ne'
  have hdet : Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := by
    have hdet_eq : Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) =
        det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
      simp [Split.det3, det3, cross, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_three]
      ring
    rw [hdet_eq]; exact det3_e026_ne F
  have hlag := lagrange_det3_basis (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) v
  simp only [hv0, hv2, hv6, zero_smul, zero_add] at hlag
  exact (smul_eq_zero.mp hlag).resolve_left hdet

private lemma germ_fac_A2t5_E1 (F : S0xFac 9 s0x_S24 x)
    (hnBC : t0_nB x < t0_nC x) :
    GermAtE1 (wall_cellA2_t5_12_62 F).fac (wall_cellA2_t5_12_62 F).E0
      (wall_cellA2_t5_12_62 F).E1 := by
  set E1 := x 6 - x 2
  have h3 : 0 < ⟪F.N 3, E1⟫ := by
    have hDbc : 0 < t0_Delta_bc x := t0_Delta_bc_pos F
    have e4 := fac_eval F 3 4
    have e5 := fac_eval F 3 5
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
    have hmul : t0_Delta_bc x * ⟪F.N 3, E1⟫ = (t0_nC x - t0_nB x) * (-F.f 3 (x 1)) := by
      rw [← F.hN 3 (x 6) (x 2)]
      unfold t0_Delta_bc t0_nB t0_nC
      linear_combination (oblX6 x 4 + oblX2 x 4) * e5 - (oblX6 x 5 + oblX2 x 5) * e4
    have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
    have hpos : 0 < t0_Delta_bc x * ⟪F.N 3, E1⟫ := by rw [hmul]; nlinarith
    exact pos_of_mul_pos_right hpos hDbc.le
  have h4 : 0 < ⟪F.N 4, E1⟫ := by
    rw [← F.hN 4 (x 6) (x 2), F.zero 4 6 (by decide)]
    linarith [F.neg 4 2 (by decide)]
  have h8 : 0 < ⟪F.N 8, E1⟫ := by
    rw [← F.hN 8 (x 6) (x 2), F.zero 8 6 (by decide)]
    linarith [F.neg 8 2 (by decide)]
  intro i
  fin_cases i
  · exact Or.inl h3
  · exact Or.inl h4
  · exact Or.inl h8

/-- **GR1 (`z_5 = z_0` tie on `A2.t5_12_62`):** breaks `z_5 = z_0` at `E0' = x 1 - x 2`
provided `z_3 ≠ z_6` at `E1` (or at `E0'`). -/
theorem not_wallE_A2t5_of_P1Z_tie50 (F : S0xFac 9 s0x_S24 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (heq50 : ⟪x 5 - x 1, x 6 - x 2⟫ = ⟪x 0 - x 1, x 6 - x 2⟫)
    (h50_E0 : ⟪x 5 - x 1, x 1 - x 2⟫ ≠ ⟪x 0 - x 1, x 1 - x 2⟫)
    (h36 : ⟪x 6 - x 1, x 6 - x 2⟫ ≠ ⟪x 3 - x 1, x 6 - x 2⟫ ∨
           ⟪x 6 - x 1, x 1 - x 2⟫ ≠ ⟪x 3 - x 1, x 1 - x 2⟫) :
    ¬ WallE_cellA2_t5_12_62 x F := by
  have hz0 : ⟪x 0 - x 1, x 6 - x 2⟫ < 0 := by
    rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right]; linarith
  have hz6 : 0 < ⟪x 6 - x 1, x 6 - x 2⟫ := z6_pos_E1_of_hbc F hbc
  have h50_E1 : ⟪x 5 - x 0, x 6 - x 2⟫ = 0 := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
  have h05_E1 : ⟪x 0 - x 5, x 6 - x 2⟫ = 0 := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left, h50_E1, neg_zero]
  have h03 : ⟪x 0 - x 1, x 6 - x 2⟫ < ⟪x 3 - x 1, x 6 - x 2⟫ := by
    have hfd := e1_frontDiag_depth F hnBC.le
    by_contra hle
    have hmax : max ⟪x 0 - x 1, x 6 - x 2⟫ ⟪x 3 - x 1, x 6 - x 2⟫ = ⟪x 0 - x 1, x 6 - x 2⟫ :=
      max_eq_left (not_lt.mp hle)
    have hmin : min ⟪x 5 - x 1, x 6 - x 2⟫ ⟪x 6 - x 1, x 6 - x 2⟫ = ⟪x 0 - x 1, x 6 - x 2⟫ := by
      rw [heq50]; exact min_eq_left (by linarith)
    linarith
  have h53 : 0 < ⟪x 3 - x 5, x 6 - x 2⟫ := by
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
  have hfac := germ_fac_A2t5_E1 F hnBC
  have h63_E1 : ⟪x 6 - x 1, x 6 - x 2⟫ ≠ ⟪x 3 - x 1, x 6 - x 2⟫ ∨
      (⟪x 6 - x 1, x 6 - x 2⟫ = ⟪x 3 - x 1, x 6 - x 2⟫ ∧
       ⟪x 6 - x 1, x 1 - x 2⟫ ≠ ⟪x 3 - x 1, x 1 - x 2⟫) := by
    by_cases h : ⟪x 6 - x 1, x 6 - x 2⟫ = ⟪x 3 - x 1, x 6 - x 2⟫
    · exact Or.inr ⟨h, h36.resolve_left (not_not.mpr h)⟩
    · exact Or.inl h
  rcases h63_E1 with hne63 | ⟨heq63, hne63_E0⟩
  · rcases lt_or_gt_of_ne h50_E0 with h50_neg | h50_pos
    · have h05_E0 : 0 < ⟪x 0 - x 5, x 1 - x 2⟫ := by
        rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      rcases lt_or_gt_of_ne hne63 with h36_lt | h63_lt
      · refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t5_12_62 F) _ hfac
          (Or.inl ⟨1, 1, fun j => ?_⟩)
        fin_cases j <;> dsimp only <;>
          (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
        · right; exact ⟨h05_E1, h05_E0⟩
        · left; change 0 < ⟪x 3 - x 5, x 6 - x 2⟫; exact h53
        · left; change 0 < ⟪x 3 - x 6, x 6 - x 2⟫
          rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
        · left; change 0 < ⟪x 6 - x 1, x 6 - x 2⟫; exact hz6
        · left; change 0 < ⟪x 1 - x 0, x 6 - x 2⟫
          rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
      · refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t5_12_62 F) _ hfac
          (Or.inl ⟨1, 2, fun j => ?_⟩)
        fin_cases j <;> dsimp only <;>
          (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
        · right; exact ⟨h05_E1, h05_E0⟩
        · left; change 0 < ⟪x 3 - x 5, x 6 - x 2⟫; exact h53
        · left; change 0 < ⟪x 6 - x 3, x 6 - x 2⟫
          rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
        · left; change 0 < ⟪x 6 - x 1, x 6 - x 2⟫; exact hz6
        · left; change 0 < ⟪x 1 - x 0, x 6 - x 2⟫
          rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
    · have h50_E0' : 0 < ⟪x 5 - x 0, x 1 - x 2⟫ := by
        rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
      rcases lt_or_gt_of_ne hne63 with h36_lt | h63_lt
      · refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t5_12_62 F) _ hfac
          (Or.inl ⟨0, 2, fun j => ?_⟩)
        fin_cases j <;> dsimp only <;>
          (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
        · right; exact ⟨h50_E1, h50_E0'⟩
        · left; change 0 < ⟪x 3 - x 5, x 6 - x 2⟫; exact h53
        · left; change 0 < ⟪x 3 - x 6, x 6 - x 2⟫
          rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
        · left; change 0 < ⟪x 6 - x 1, x 6 - x 2⟫; exact hz6
        · left; change 0 < ⟪x 1 - x 0, x 6 - x 2⟫
          rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
      · refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t5_12_62 F) _ hfac
          (Or.inl ⟨0, 3, fun j => ?_⟩)
        fin_cases j <;> dsimp only <;>
          (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
        · right; exact ⟨h50_E1, h50_E0'⟩
        · left; change 0 < ⟪x 3 - x 5, x 6 - x 2⟫; exact h53
        · left; change 0 < ⟪x 6 - x 3, x 6 - x 2⟫
          rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
        · left; change 0 < ⟪x 6 - x 1, x 6 - x 2⟫; exact hz6
        · left; change 0 < ⟪x 1 - x 0, x 6 - x 2⟫
          rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
  · have h63_0 : ⟪x 6 - x 3, x 6 - x 2⟫ = 0 := by
      rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
    have h36_0 : ⟪x 3 - x 6, x 6 - x 2⟫ = 0 := by
      rw [show x 3 - x 6 = -(x 6 - x 3) by abel, inner_neg_left, h63_0, neg_zero]
    rcases lt_or_gt_of_ne h50_E0 with h50_neg | h50_pos
    · have h05_E0 : 0 < ⟪x 0 - x 5, x 1 - x 2⟫ := by
        rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      rcases lt_or_gt_of_ne hne63_E0 with h36_lt | h63_lt
      · refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t5_12_62 F) _ hfac
          (Or.inl ⟨1, 1, fun j => ?_⟩)
        fin_cases j <;> dsimp only <;>
          (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
        · right; exact ⟨h05_E1, h05_E0⟩
        · left; change 0 < ⟪x 3 - x 5, x 6 - x 2⟫; exact h53
        · right; change ⟪x 3 - x 6, x 6 - x 2⟫ = 0 ∧ 0 < ⟪x 3 - x 6, x 1 - x 2⟫
          refine ⟨h36_0, ?_⟩
          rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
        · left; change 0 < ⟪x 6 - x 1, x 6 - x 2⟫; exact hz6
        · left; change 0 < ⟪x 1 - x 0, x 6 - x 2⟫
          rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
      · refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t5_12_62 F) _ hfac
          (Or.inl ⟨1, 2, fun j => ?_⟩)
        fin_cases j <;> dsimp only <;>
          (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
        · right; exact ⟨h05_E1, h05_E0⟩
        · left; change 0 < ⟪x 3 - x 5, x 6 - x 2⟫; exact h53
        · right; change ⟪x 6 - x 3, x 6 - x 2⟫ = 0 ∧ 0 < ⟪x 6 - x 3, x 1 - x 2⟫
          refine ⟨h63_0, ?_⟩
          rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
        · left; change 0 < ⟪x 6 - x 1, x 6 - x 2⟫; exact hz6
        · left; change 0 < ⟪x 1 - x 0, x 6 - x 2⟫
          rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
    · have h50_E0' : 0 < ⟪x 5 - x 0, x 1 - x 2⟫ := by
        rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
      rcases lt_or_gt_of_ne hne63_E0 with h36_lt | h63_lt
      · refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t5_12_62 F) _ hfac
          (Or.inl ⟨0, 2, fun j => ?_⟩)
        fin_cases j <;> dsimp only <;>
          (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
        · right; exact ⟨h50_E1, h50_E0'⟩
        · left; change 0 < ⟪x 3 - x 5, x 6 - x 2⟫; exact h53
        · right; change ⟪x 3 - x 6, x 6 - x 2⟫ = 0 ∧ 0 < ⟪x 3 - x 6, x 1 - x 2⟫
          refine ⟨h36_0, ?_⟩
          rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
        · left; change 0 < ⟪x 6 - x 1, x 6 - x 2⟫; exact hz6
        · left; change 0 < ⟪x 1 - x 0, x 6 - x 2⟫
          rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
      · refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t5_12_62 F) _ hfac
          (Or.inl ⟨0, 3, fun j => ?_⟩)
        fin_cases j <;> dsimp only <;>
          (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
        · right; exact ⟨h50_E1, h50_E0'⟩
        · left; change 0 < ⟪x 3 - x 5, x 6 - x 2⟫; exact h53
        · right; change ⟪x 6 - x 3, x 6 - x 2⟫ = 0 ∧ 0 < ⟪x 6 - x 3, x 1 - x 2⟫
          refine ⟨h63_0, ?_⟩
          rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
        · left; change 0 < ⟪x 6 - x 1, x 6 - x 2⟫; exact hz6
        · left; change 0 < ⟪x 1 - x 0, x 6 - x 2⟫
          rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith

/-- **GR1 (`z_5 = z_3` tie on `A2.t5_12_62`):** breaks `z_5 = z_3` at `E0' = x 1 - x 2`. -/
theorem not_wallE_A2t5_of_P1Z_tie53 (F : S0xFac 9 s0x_S24 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hne50 : ⟪x 5 - x 1, x 6 - x 2⟫ ≠ ⟪x 0 - x 1, x 6 - x 2⟫)
    (heq53 : ⟪x 5 - x 1, x 6 - x 2⟫ = ⟪x 3 - x 1, x 6 - x 2⟫)
    (h53_E0 : ⟪x 5 - x 1, x 1 - x 2⟫ ≠ ⟪x 3 - x 1, x 1 - x 2⟫) :
    ¬ WallE_cellA2_t5_12_62 x F := by
  have hz0 : ⟪x 0 - x 1, x 6 - x 2⟫ < 0 := by
    rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right]; linarith
  have hz6 : 0 < ⟪x 6 - x 1, x 6 - x 2⟫ := z6_pos_E1_of_hbc F hbc
  have h53_E1 : ⟪x 5 - x 3, x 6 - x 2⟫ = 0 := by
    rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
  have h35_E1 : ⟪x 3 - x 5, x 6 - x 2⟫ = 0 := by
    rw [show x 3 - x 5 = -(x 5 - x 3) by abel, inner_neg_left, h53_E1, neg_zero]
  have hfac := germ_fac_A2t5_E1 F hnBC
  rcases lt_or_gt_of_ne hne50 with h50 | h05
  · have h36 : 0 < ⟪x 6 - x 3, x 6 - x 2⟫ := by
      rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
    rcases lt_or_gt_of_ne h53_E0 with h53_neg | h53_pos
    · have h35_E0 : 0 < ⟪x 3 - x 5, x 1 - x 2⟫ := by
        rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t5_12_62 F) _ hfac
        (Or.inl ⟨1, 2, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · left; change 0 < ⟪x 0 - x 5, x 6 - x 2⟫
        rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      · right; exact ⟨h35_E1, h35_E0⟩
      · left; change 0 < ⟪x 6 - x 3, x 6 - x 2⟫; exact h36
      · left; change 0 < ⟪x 6 - x 1, x 6 - x 2⟫; exact hz6
      · left; change 0 < ⟪x 1 - x 0, x 6 - x 2⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
    · have h53_E0' : 0 < ⟪x 5 - x 3, x 1 - x 2⟫ := by
        rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
      refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t5_12_62 F) _ hfac
        (Or.inl ⟨2, 1, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · left; change 0 < ⟪x 0 - x 5, x 6 - x 2⟫
        rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      · right; exact ⟨h53_E1, h53_E0'⟩
      · left; change 0 < ⟪x 6 - x 3, x 6 - x 2⟫; exact h36
      · left; change 0 < ⟪x 6 - x 1, x 6 - x 2⟫; exact hz6
      · left; change 0 < ⟪x 1 - x 0, x 6 - x 2⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
  · have h63 : ⟪x 6 - x 1, x 6 - x 2⟫ < ⟪x 3 - x 1, x 6 - x 2⟫ := by
      have hfd := e1_frontDiag_depth F hnBC.le
      have hmax : max ⟪x 0 - x 1, x 6 - x 2⟫ ⟪x 3 - x 1, x 6 - x 2⟫ = ⟪x 3 - x 1, x 6 - x 2⟫ :=
        max_eq_right (by linarith)
      rw [hmax] at hfd
      by_contra hle
      have hmin : min ⟪x 5 - x 1, x 6 - x 2⟫ ⟪x 6 - x 1, x 6 - x 2⟫ = ⟪x 3 - x 1, x 6 - x 2⟫ := by
        rw [heq53]; exact min_eq_left (not_lt.mp hle)
      linarith
    have h36 : 0 < ⟪x 3 - x 6, x 6 - x 2⟫ := by
      rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
    rcases lt_or_gt_of_ne h53_E0 with h53_neg | h53_pos
    · have h35_E0 : 0 < ⟪x 3 - x 5, x 1 - x 2⟫ := by
        rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t5_12_62 F) _ hfac
        (Or.inl ⟨0, 2, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · left; change 0 < ⟪x 5 - x 0, x 6 - x 2⟫
        rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
      · right; exact ⟨h35_E1, h35_E0⟩
      · left; change 0 < ⟪x 3 - x 6, x 6 - x 2⟫; exact h36
      · left; change 0 < ⟪x 6 - x 1, x 6 - x 2⟫; exact hz6
      · left; change 0 < ⟪x 1 - x 0, x 6 - x 2⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
    · have h53_E0' : 0 < ⟪x 5 - x 3, x 1 - x 2⟫ := by
        rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
      refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t5_12_62 F) _ hfac
        (Or.inl ⟨0, 1, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · left; change 0 < ⟪x 5 - x 0, x 6 - x 2⟫
        rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
      · right; exact ⟨h53_E1, h53_E0'⟩
      · left; change 0 < ⟪x 3 - x 6, x 6 - x 2⟫; exact h36
      · left; change 0 < ⟪x 6 - x 1, x 6 - x 2⟫; exact hz6
      · left; change 0 < ⟪x 1 - x 0, x 6 - x 2⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith

/-- **GR1, two-wall form (`not_wallE_A2t7_A2t5_of_P1Z`):** the complete `P1-Z` theorem only needs the two `A2`
walls `t7_32_62` and `t5_12_62` of `(x, F)` (so it applies on the `π_24` twin through `AllWallE` of the twin). -/
theorem not_wallE_A2t7_A2t5_of_P1Z (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (h36 : ⟪x 6 - x 1, x 6 - x 2⟫ ≠ ⟪x 3 - x 1, x 6 - x 2⟫ ∨
           ⟪x 6 - x 1, x 1 - x 2⟫ ≠ ⟪x 3 - x 1, x 1 - x 2⟫) :
    ¬ (WallE_cellA2_t7_32_62 x F ∧ WallE_cellA2_t5_12_62 x F) := by
  rintro ⟨hA2t7, hA2t5⟩
  by_cases heq50 : ⟪x 5 - x 1, x 6 - x 2⟫ = ⟪x 0 - x 1, x 6 - x 2⟫
  · by_cases heq50_E0 : ⟪x 5 - x 1, x 3 - x 2⟫ = ⟪x 0 - x 1, x 3 - x 2⟫
    · have hne50_E0' : ⟪x 5 - x 1, x 1 - x 2⟫ ≠ ⟪x 0 - x 1, x 1 - x 2⟫ := by
        intro heq
        have h1 : ⟪x 5 - x 0, x 6 - x 2⟫ = 0 := by
          rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
        have h2 : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := by
          rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
        have h3' : ⟪x 5 - x 0, x 1 - x 2⟫ = 0 := by
          rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
        have hv : x 5 - x 0 = 0 := p1z_span_break F h1 h2 h3'
        have hx50 : x 5 = x 0 := sub_eq_zero.mp hv
        have hf05 : F.f 0 (x 5) < 0 := F.neg 0 5 (by decide)
        rw [hx50, F.zero 0 0 (by decide)] at hf05
        exact lt_irrefl 0 hf05
      exact not_wallE_A2t5_of_P1Z_tie50 F hnBC hacab hbc heq50 hne50_E0' h36 hA2t5
    · exact not_wallE_A2t7_of_P1Z_tie50 F hω4 hnBC hacab hbc heq50 heq50_E0 hA2t7
  · by_cases heq53 : ⟪x 5 - x 1, x 6 - x 2⟫ = ⟪x 3 - x 1, x 6 - x 2⟫
    · by_cases heq53_E0 : ⟪x 5 - x 1, x 3 - x 2⟫ = ⟪x 3 - x 1, x 3 - x 2⟫
      · have hne53_E0' : ⟪x 5 - x 1, x 1 - x 2⟫ ≠ ⟪x 3 - x 1, x 1 - x 2⟫ := by
          intro heq
          have h1 : ⟪x 5 - x 3, x 6 - x 2⟫ = 0 := by
            rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
          have h2 : ⟪x 5 - x 3, x 3 - x 2⟫ = 0 := by
            rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
          have h3' : ⟪x 5 - x 3, x 1 - x 2⟫ = 0 := by
            rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
          have hv : x 5 - x 3 = 0 := p1z_span_break F h1 h2 h3'
          have hx53 : x 5 = x 3 := sub_eq_zero.mp hv
          have hf85 : F.f 8 (x 5) < 0 := F.neg 8 5 (by decide)
          rw [hx53, F.zero 8 3 (by decide)] at hf85
          exact lt_irrefl 0 hf85
        exact not_wallE_A2t5_of_P1Z_tie53 F hnBC hacab hbc heq50 heq53 hne53_E0' hA2t5
      · exact not_wallE_A2t7_of_P1Z_tie53 F hω4 hnBC hacab hbc heq50 heq53 heq53_E0 hA2t7
    · exact not_wallE_A2t7_of_P1Z_all F hω4 hnBC hacab hbc heq50 heq53 hA2t7

/-- **GR1 (`not_coreWallE3_of_P1Z`):** Complete `P1-Z` theorem on `CoreWallE3`
needing ONLY the `P1-Z` facet hypotheses plus `h36` for the simultaneous `d_0` double-tie. -/
theorem not_coreWallE3_of_P1Z (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (h36 : ⟪x 6 - x 1, x 6 - x 2⟫ ≠ ⟪x 3 - x 1, x 6 - x 2⟫ ∨
           ⟪x 6 - x 1, x 1 - x 2⟫ ≠ ⟪x 3 - x 1, x 1 - x 2⟫) :
    ¬ CoreWallE3 x F := fun h3 =>
  not_wallE_A2t7_A2t5_of_P1Z F hω4 hnBC hacab hbc h36 ⟨h3.1.1.1.1.1, h3.1.2.1⟩

/-! ## GR2: `P.t5_21_61` — `Fact P-Auto`, `Theorem P126-LevelChord` (E3), and Endpoint Germs (E4) -/

/-- **GR2 (`Fact P-Auto`):** when `0 ≤ t0_nB x` and `0 ≤ t0_nC x`, `⟪x 0 - x 1, w⟫ ≤ 0`,
and `0 ≤ ⟪x 2 - x 1, w⟫, 0 ≤ ⟪x 6 - x 1, w⟫` (not both zero), both `z_0(w) < z_4(w)` and
`z_0(w) < z_5(w)` hold automatically. -/
theorem fact_P_auto (F : S0xFac 9 s0x_S24 x) (hnB : 0 ≤ t0_nB x) (hnC : 0 ≤ t0_nC x)
    {w : ℝ³} (hz0 : ⟪x 0 - x 1, w⟫ ≤ 0) (hz2 : 0 ≤ ⟪x 2 - x 1, w⟫) (hz6 : 0 ≤ ⟪x 6 - x 1, w⟫)
    (hz26 : 0 < ⟪x 2 - x 1, w⟫ ∨ 0 < ⟪x 6 - x 1, w⟫) :
    ⟪x 0 - x 1, w⟫ < ⟪x 4 - x 1, w⟫ ∧ ⟪x 0 - x 1, w⟫ < ⟪x 5 - x 1, w⟫ := by
  have T := type24OfFac F
  have hDbc := t0_Delta_bc_pos F
  have hB3 : 0 ≤ t0_nB x / t0_Delta_bc x := div_nonneg hnB hDbc.le
  have hC3 : 0 ≤ t0_nC x / t0_Delta_bc x := div_nonneg hnC hDbc.le
  have hone_sub : ∀ v : Fin 7, v = 4 ∨ v = 5 →
      1 - oblX0 x v = (t0_nB x / t0_Delta_bc x) * oblX2 x v +
        (t0_nC x / t0_Delta_bc x) * oblX6 x v := by
    intro v hv
    have ev : F.f 3 (x v) = 0 := by
      rcases hv with rfl | rfl <;> exact F.zero 3 _ (by decide)
    have e3v := fac_eval F 3 v
    rw [ev] at e3v
    have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
    have hf32 : F.f 3 (x 2) - F.f 3 (x 1) = (t0_nB x / t0_Delta_bc x) * (-F.f 3 (x 1)) := by
      have e4 := fac_eval F 3 4
      have e5 := fac_eval F 3 5
      rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
      rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
      have hmul : t0_Delta_bc x * F.f 3 (x 2) = (t0_Delta_bc x - t0_nB x) * F.f 3 (x 1) := by
        unfold t0_Delta_bc t0_nB
        linear_combination oblX6 x 5 * e4 - oblX6 x 4 * e5
      field_simp [hDbc.ne']; linarith
    have hf36 : F.f 3 (x 6) - F.f 3 (x 1) = (t0_nC x / t0_Delta_bc x) * (-F.f 3 (x 1)) := by
      have e4 := fac_eval F 3 4
      have e5 := fac_eval F 3 5
      rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
      rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
      have hmul : t0_Delta_bc x * F.f 3 (x 6) = (t0_Delta_bc x - t0_nC x) * F.f 3 (x 1) := by
        unfold t0_Delta_bc t0_nC
        linear_combination oblX2 x 4 * e5 - oblX2 x 5 * e4
      field_simp [hDbc.ne']; linarith
    have hmul : (1 - oblX0 x v) * (-F.f 3 (x 1)) =
        ((t0_nB x / t0_Delta_bc x) * oblX2 x v +
          (t0_nC x / t0_Delta_bc x) * oblX6 x v) * (-F.f 3 (x 1)) := by
      rw [F.zero 3 0 (by decide)] at e3v
      linear_combination e3v + oblX2 x v * hf32 + oblX6 x v * hf36
    exact mul_right_cancel₀ (neg_pos.mpr hf1).ne' hmul
  have ha4_le : oblX0 x 4 ≤ 1 := by
    have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
    have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
    have he4 := hone_sub 4 (Or.inl rfl)
    have : 0 ≤ (t0_nB x / t0_Delta_bc x) * oblX2 x 4 +
        (t0_nC x / t0_Delta_bc x) * oblX6 x 4 :=
      add_nonneg (mul_nonneg hB3 hb4.le) (mul_nonneg hC3 hc4.le)
    linarith
  have ha5_le : oblX0 x 5 ≤ 1 := by
    have hb5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
    have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
    have he5 := hone_sub 5 (Or.inr rfl)
    have : 0 ≤ (t0_nB x / t0_Delta_bc x) * oblX2 x 5 +
        (t0_nC x / t0_Delta_bc x) * oblX6 x 5 :=
      add_nonneg (mul_nonneg hB3 hb5.le) (mul_nonneg hC3 hc5.le)
    linarith
  have hdiff : ∀ v : Fin 7, v = 4 ∨ v = 5 →
      ⟪x v - x 1, w⟫ - ⟪x 0 - x 1, w⟫ =
        (1 - oblX0 x v) * (-⟪x 0 - x 1, w⟫) + oblX2 x v * ⟪x 2 - x 1, w⟫ +
          oblX6 x v * ⟪x 6 - x 1, w⟫ := by
    intro v _
    have hdec := T.rep v
    have hdec' : x v - x 1 = oblX0 x v • (x 0 - x 1) +
        oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
      rw [hdec]; abel
    have hi : ⟪x v - x 1, w⟫ = oblX0 x v * ⟪x 0 - x 1, w⟫ +
        oblX2 x v * ⟪x 2 - x 1, w⟫ + oblX6 x v * ⟪x 6 - x 1, w⟫ := by
      conv_lhs => rw [hdec']
      simp only [inner_add_left, real_inner_smul_left]
    rw [hi]; ring
  refine ⟨?_, ?_⟩
  · have hd := hdiff 4 (Or.inl rfl)
    have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
    have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
    have h1 : 0 ≤ (1 - oblX0 x 4) * (-⟪x 0 - x 1, w⟫) :=
      mul_nonneg (sub_nonneg.mpr ha4_le) (neg_nonneg.mpr hz0)
    have h2 : 0 < oblX2 x 4 * ⟪x 2 - x 1, w⟫ + oblX6 x 4 * ⟪x 6 - x 1, w⟫ := by
      rcases hz26 with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos hb4 h) (mul_nonneg hc4.le hz6)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hb4.le hz2) (mul_pos hc4 h)
    linarith
  · have hd := hdiff 5 (Or.inr rfl)
    have hb5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
    have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
    have h1 : 0 ≤ (1 - oblX0 x 5) * (-⟪x 0 - x 1, w⟫) :=
      mul_nonneg (sub_nonneg.mpr ha5_le) (neg_nonneg.mpr hz0)
    have h2 : 0 < oblX2 x 5 * ⟪x 2 - x 1, w⟫ + oblX6 x 5 * ⟪x 6 - x 1, w⟫ := by
      rcases hz26 with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos hb5 h) (mul_nonneg hc5.le hz6)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hb5.le hz2) (mul_pos hc5 h)
    linarith

/-- Level-chord parameter `l_= := (g_b - G_bc) / (g_b + g_c - 2 G_bc)` on `[e2, e6]`. -/
noncomputable def pt5LevelL (x : Fin 7 → ℝ³) : ℝ :=
  (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫) /
    (⟪x 2 - x 1, x 2 - x 1⟫ + ⟪x 6 - x 1, x 6 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫)

/-- Level-chord vector `w_= = (1 - l_=) • e2 + l_= • e6`. -/
noncomputable def pt5LevelW (x : Fin 7 → ℝ³) : ℝ³ :=
  (1 - pt5LevelL x) • (x 2 - x 1) + pt5LevelL x • (x 6 - x 1)

lemma pt5Level_props (hgb_gt : ⟪x 2 - x 1, x 6 - x 1⟫ < ⟪x 2 - x 1, x 2 - x 1⟫)
    (hgc_gt : ⟪x 2 - x 1, x 6 - x 1⟫ < ⟪x 6 - x 1, x 6 - x 1⟫) :
    0 < pt5LevelL x ∧ pt5LevelL x < 1 ∧
      ⟪x 2 - x 1, pt5LevelW x⟫ = ⟪x 6 - x 1, pt5LevelW x⟫ ∧
      ⟪x 2 - x 6, (x 6 - x 1) - (x 2 - x 1)⟫ < 0 := by
  have hne : (x 2 - x 1) - (x 6 - x 1) ≠ 0 := by
    intro h0
    have h26 : x 2 - x 1 = x 6 - x 1 := sub_eq_zero.mp h0
    rw [h26] at hgb_gt; exact lt_irrefl _ hgb_gt
  have hnorm_pos : 0 < ⟪(x 2 - x 1) - (x 6 - x 1), (x 2 - x 1) - (x 6 - x 1)⟫ :=
    real_inner_self_pos.mpr hne
  have hnorm_eq : ⟪(x 2 - x 1) - (x 6 - x 1), (x 2 - x 1) - (x 6 - x 1)⟫ =
      ⟪x 2 - x 1, x 2 - x 1⟫ + ⟪x 6 - x 1, x 6 - x 1⟫ -
        2 * ⟪x 2 - x 1, x 6 - x 1⟫ := by
    have h1 : ⟪(x 2 - x 1) - (x 6 - x 1), (x 2 - x 1) - (x 6 - x 1)⟫ =
        ⟪x 2 - x 1, (x 2 - x 1) - (x 6 - x 1)⟫ - ⟪x 6 - x 1, (x 2 - x 1) - (x 6 - x 1)⟫ :=
      inner_sub_left _ _ _
    have h2 : ⟪x 2 - x 1, (x 2 - x 1) - (x 6 - x 1)⟫ =
        ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ := inner_sub_right _ _ _
    have h3 : ⟪x 6 - x 1, (x 2 - x 1) - (x 6 - x 1)⟫ =
        ⟪x 6 - x 1, x 2 - x 1⟫ - ⟪x 6 - x 1, x 6 - x 1⟫ := inner_sub_right _ _ _
    have h4 : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ :=
      real_inner_comm (x 2 - x 1) (x 6 - x 1)
    linarith
  have hden_pos : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ + ⟪x 6 - x 1, x 6 - x 1⟫ -
      2 * ⟪x 2 - x 1, x 6 - x 1⟫ := by linarith
  have hl0 : 0 < pt5LevelL x := div_pos (sub_pos.mpr hgb_gt) hden_pos
  have hl1 : pt5LevelL x < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have heq : ⟪x 2 - x 1, pt5LevelW x⟫ = ⟪x 6 - x 1, pt5LevelW x⟫ := by
    set a := x 2 - x 1
    set b := x 6 - x 1
    set D := ⟪a, a⟫ + ⟪b, b⟫ - 2 * ⟪a, b⟫
    have hD : D ≠ 0 := hden_pos.ne'
    have hcomm : ⟪b, a⟫ = ⟪a, b⟫ := real_inner_comm a b
    unfold pt5LevelW pt5LevelL
    simp only [inner_add_right, real_inner_smul_right]
    change (1 - (⟪a, a⟫ - ⟪a, b⟫) / D) * ⟪a, a⟫ + ((⟪a, a⟫ - ⟪a, b⟫) / D) * ⟪a, b⟫ =
      (1 - (⟪a, a⟫ - ⟪a, b⟫) / D) * ⟪b, a⟫ + ((⟪a, a⟫ - ⟪a, b⟫) / D) * ⟪b, b⟫
    rw [hcomm]
    field_simp [hD]
    ring
  have hslope : ⟪x 2 - x 6, (x 6 - x 1) - (x 2 - x 1)⟫ < 0 := by
    rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel,
      show (x 6 - x 1) - (x 2 - x 1) = -((x 2 - x 1) - (x 6 - x 1)) by abel,
      inner_neg_right]
    linarith
  exact ⟨hl0, hl1, heq, hslope⟩

private lemma not_wallE_P_t5_of_interior_rForm (F : S0xFac 9 s0x_S24 x)
    {l0 : ℝ} (hl0 : 0 < l0) (hl1 : l0 < 1)
    {dir : ℝ³} (hdir : dir = (x 6 - x 1) - (x 2 - x 1) ∨ dir = -((x 6 - x 1) - (x 2 - x 1)))
    (hfac : ∀ i : Fin 5, 0 < ⟪(wall_cellP_t5_21_61 F).fac i, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫ ∨
      (⟪(wall_cellP_t5_21_61 F).fac i, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫ = 0 ∧
        0 < ⟪(wall_cellP_t5_21_61 F).fac i, dir⟫))
    (i0 : ZMod cellP.k) (L : ℕ)
    (hr : ∀ j : ZMod cellP.k,
      0 < ⟪rForm (fun i => x (cellP.r i)) i0 L j, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫ ∨
      (⟪rForm (fun i => x (cellP.r i)) i0 L j, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫ = 0 ∧
        0 < ⟪rForm (fun i => x (cellP.r i)) i0 L j, dir⟫)) :
    ¬ WallE_cellP_t5_21_61 x F := by
  intro hW
  refine hW.1 i0 L ?_
  have hE : (wall_cellP_t5_21_61 F).E0 = x 2 - x 1 ∧ (wall_cellP_t5_21_61 F).E1 = x 6 - x 1 := ⟨rfl, rfl⟩
  rcases hdir with rfl | rfl
  · refine segLet_of_interior_rise_dir _ _ _ hl0 hl1 (fun j => ?_)
    rcases j with i | j
    · simpa [hE.1, hE.2] using hfac i
    · simpa [hE.1, hE.2] using hr j
  · refine segLet_of_interior_fall_dir _ _ _ hl0 hl1 (fun j => ?_)
    rcases j with i | j
    · simpa [hE.1, hE.2] using hfac i
    · simpa [hE.1, hE.2] using hr j

/-- **GR2 (`Theorem P126-LevelChord`, E3):** at `w_= = pt5LevelW x`, whenever all 5 facets
of `wall_cellP_t5_21_61` are strictly positive at `w_=`, `z_0(w_=) < min(z_4(w_=), z_5(w_=))`,
and `¬ (z_4(w_=) ≥ z_2(w_=) ∧ z_5(w_=) ≥ z_2(w_=))` (Cases L1, L2, L3 plus single ties),
`¬ WallE_cellP_t5_21_61 x F` holds. -/
theorem not_wallE_P_t5_of_levelChord (F : S0xFac 9 s0x_S24 x)
    (hgb_gt : ⟪x 2 - x 1, x 6 - x 1⟫ < ⟪x 2 - x 1, x 2 - x 1⟫)
    (hgc_gt : ⟪x 2 - x 1, x 6 - x 1⟫ < ⟪x 6 - x 1, x 6 - x 1⟫)
    (hfac : ∀ i : Fin 5, 0 < ⟪(wall_cellP_t5_21_61 F).fac i, pt5LevelW x⟫)
    (hz04 : ⟪x 0 - x 1, pt5LevelW x⟫ < ⟪x 4 - x 1, pt5LevelW x⟫)
    (hz05 : ⟪x 0 - x 1, pt5LevelW x⟫ < ⟪x 5 - x 1, pt5LevelW x⟫)
    (hcases :
      (⟪x 4 - x 1, pt5LevelW x⟫ < ⟪x 2 - x 1, pt5LevelW x⟫ ∧
        ⟪x 5 - x 1, pt5LevelW x⟫ < ⟪x 2 - x 1, pt5LevelW x⟫) ∨
      (⟪x 2 - x 1, pt5LevelW x⟫ ≤ ⟪x 4 - x 1, pt5LevelW x⟫ ∧
        ⟪x 5 - x 1, pt5LevelW x⟫ < ⟪x 2 - x 1, pt5LevelW x⟫ ∧
        (⟪x 4 - x 1, pt5LevelW x⟫ = ⟪x 2 - x 1, pt5LevelW x⟫ →
          ⟪x 6 - x 4, (x 6 - x 1) - (x 2 - x 1)⟫ ≠ 0)) ∨
      (⟪x 4 - x 1, pt5LevelW x⟫ < ⟪x 2 - x 1, pt5LevelW x⟫ ∧
        ⟪x 2 - x 1, pt5LevelW x⟫ ≤ ⟪x 5 - x 1, pt5LevelW x⟫ ∧
        (⟪x 5 - x 1, pt5LevelW x⟫ = ⟪x 2 - x 1, pt5LevelW x⟫ →
          ⟪x 5 - x 2, (x 2 - x 1) - (x 6 - x 1)⟫ ≠ 0))) :
    ¬ WallE_cellP_t5_21_61 x F := by
  obtain ⟨hl0, hl1, heq26, hslope⟩ := pt5Level_props hgb_gt hgc_gt
  let w := pt5LevelW x
  let d := (x 6 - x 1) - (x 2 - x 1)
  have hz62_d : 0 < ⟪x 6 - x 2, d⟫ := by
    dsimp only [d]
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_left]; linarith
  have hz26_d : 0 < ⟪x 2 - x 6, -d⟫ := by
    dsimp only [d]
    rw [inner_neg_right]; linarith
  have he40 : 0 < ⟪x 4 - x 0, w⟫ := by
    dsimp only [w]; rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
  have he26_0 : ⟪x 2 - x 6, w⟫ = 0 := by
    dsimp only [w]; rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
  have he62_0 : ⟪x 6 - x 2, w⟫ = 0 := by
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_left, he26_0, neg_zero]
  rcases hcases with ⟨h42, h52⟩ | ⟨h24, h52, htie4⟩ | ⟨h42, h25, htie5⟩
  · refine not_wallE_P_t5_of_interior_rForm F hl0 hl1 (Or.inl rfl) (fun i => Or.inl (hfac i)) 0 2 (fun j => ?_)
    fin_cases j <;> dsimp only [w] <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · left; change 0 < ⟪x 4 - x 0, pt5LevelW x⟫; exact he40
    · left; change 0 < ⟪x 6 - x 4, pt5LevelW x⟫
      rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
    · right; exact ⟨he62_0, hz62_d⟩
    · left; change 0 < ⟪x 2 - x 5, pt5LevelW x⟫
      rw [show x 2 - x 5 = (x 2 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 5 - x 0, pt5LevelW x⟫
      rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
  · rcases lt_or_eq_of_le h24 with h24_lt | h24_eq
    · refine not_wallE_P_t5_of_interior_rForm F hl0 hl1 (Or.inl rfl) (fun i => Or.inl (hfac i)) 0 1 (fun j => ?_)
      fin_cases j <;> dsimp only [w] <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · left; change 0 < ⟪x 4 - x 0, pt5LevelW x⟫; exact he40
      · left; change 0 < ⟪x 4 - x 6, pt5LevelW x⟫
        rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
      · right; exact ⟨he62_0, hz62_d⟩
      · left; change 0 < ⟪x 2 - x 5, pt5LevelW x⟫
        rw [show x 2 - x 5 = (x 2 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      · left; change 0 < ⟪x 5 - x 0, pt5LevelW x⟫
        rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
    · have he64_0 : ⟪x 6 - x 4, w⟫ = 0 := by
        dsimp only [w]; rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
      have he46_0 : ⟪x 4 - x 6, w⟫ = 0 := by
        rw [show x 4 - x 6 = -(x 6 - x 4) by abel, inner_neg_left, he64_0, neg_zero]
      rcases lt_or_gt_of_ne (htie4 h24_eq.symm) with h64_neg | h64_pos
      · refine not_wallE_P_t5_of_interior_rForm F hl0 hl1 (Or.inl rfl) (fun i => Or.inl (hfac i)) 0 1 (fun j => ?_)
        fin_cases j <;> dsimp only [w] <;>
          (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
        · left; change 0 < ⟪x 4 - x 0, pt5LevelW x⟫; exact he40
        · right; change ⟪x 4 - x 6, w⟫ = 0 ∧ 0 < ⟪x 4 - x 6, d⟫
          refine ⟨he46_0, ?_⟩
          dsimp only [d]; rw [show x 4 - x 6 = -(x 6 - x 4) by abel, inner_neg_left]; linarith
        · right; exact ⟨he62_0, hz62_d⟩
        · left; change 0 < ⟪x 2 - x 5, pt5LevelW x⟫
          rw [show x 2 - x 5 = (x 2 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
        · left; change 0 < ⟪x 5 - x 0, pt5LevelW x⟫
          rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
      · refine not_wallE_P_t5_of_interior_rForm F hl0 hl1 (Or.inl rfl) (fun i => Or.inl (hfac i)) 0 2 (fun j => ?_)
        fin_cases j <;> dsimp only [w] <;>
          (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
        · left; change 0 < ⟪x 4 - x 0, pt5LevelW x⟫; exact he40
        · right; exact ⟨he64_0, h64_pos⟩
        · right; exact ⟨he62_0, hz62_d⟩
        · left; change 0 < ⟪x 2 - x 5, pt5LevelW x⟫
          rw [show x 2 - x 5 = (x 2 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
        · left; change 0 < ⟪x 5 - x 0, pt5LevelW x⟫
          rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
  · rcases lt_or_eq_of_le h25 with h25_lt | h25_eq
    · refine not_wallE_P_t5_of_interior_rForm F hl0 hl1 (Or.inr rfl) (fun i => Or.inl (hfac i)) 0 4 (fun j => ?_)
      fin_cases j <;> dsimp only [w] <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · left; change 0 < ⟪x 4 - x 0, pt5LevelW x⟫; exact he40
      · left; change 0 < ⟪x 6 - x 4, pt5LevelW x⟫
        rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
      · right; exact ⟨he26_0, hz26_d⟩
      · left; change 0 < ⟪x 5 - x 2, pt5LevelW x⟫
        rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, inner_sub_left]; linarith
      · left; change 0 < ⟪x 5 - x 0, pt5LevelW x⟫
        rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
    · have he52_0 : ⟪x 5 - x 2, w⟫ = 0 := by
        dsimp only [w]; rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, inner_sub_left]; linarith
      have he25_0 : ⟪x 2 - x 5, w⟫ = 0 := by
        rw [show x 2 - x 5 = -(x 5 - x 2) by abel, inner_neg_left, he52_0, neg_zero]
      have hne_d : ⟪x 5 - x 2, -d⟫ ≠ 0 := by
        have : -d = (x 2 - x 1) - (x 6 - x 1) := by dsimp [d]; abel
        rw [this]; exact htie5 h25_eq.symm
      rcases lt_or_gt_of_ne hne_d with h52_neg | h52_pos
      · refine not_wallE_P_t5_of_interior_rForm F hl0 hl1 (Or.inr rfl) (fun i => Or.inl (hfac i)) 0 3 (fun j => ?_)
        fin_cases j <;> dsimp only [w] <;>
          (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
        · left; change 0 < ⟪x 4 - x 0, pt5LevelW x⟫; exact he40
        · left; change 0 < ⟪x 6 - x 4, pt5LevelW x⟫
          rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
        · right; exact ⟨he26_0, hz26_d⟩
        · right; change ⟪x 2 - x 5, w⟫ = 0 ∧ 0 < ⟪x 2 - x 5, -d⟫
          refine ⟨he25_0, ?_⟩
          dsimp only [d]; rw [show x 2 - x 5 = -(x 5 - x 2) by abel, inner_neg_left]; linarith
        · left; change 0 < ⟪x 5 - x 0, pt5LevelW x⟫
          rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
      · refine not_wallE_P_t5_of_interior_rForm F hl0 hl1 (Or.inr rfl) (fun i => Or.inl (hfac i)) 0 4 (fun j => ?_)
        fin_cases j <;> dsimp only [w] <;>
          (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
        · left; change 0 < ⟪x 4 - x 0, pt5LevelW x⟫; exact he40
        · left; change 0 < ⟪x 6 - x 4, pt5LevelW x⟫
          rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
        · right; exact ⟨he26_0, hz26_d⟩
        · right; exact ⟨he52_0, h52_pos⟩
        · left; change 0 < ⟪x 5 - x 0, pt5LevelW x⟫
          rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith

/-- **GR2 (`Theorem P126-LevelChord` on `CoreWallE3`):** corollary ruling out `CoreWallE3`. -/
theorem not_coreWallE3_of_P_t5_levelChord (F : S0xFac 9 s0x_S24 x)
    (hgb_gt : ⟪x 2 - x 1, x 6 - x 1⟫ < ⟪x 2 - x 1, x 2 - x 1⟫)
    (hgc_gt : ⟪x 2 - x 1, x 6 - x 1⟫ < ⟪x 6 - x 1, x 6 - x 1⟫)
    (hfac : ∀ i : Fin 5, 0 < ⟪(wall_cellP_t5_21_61 F).fac i, pt5LevelW x⟫)
    (hz04 : ⟪x 0 - x 1, pt5LevelW x⟫ < ⟪x 4 - x 1, pt5LevelW x⟫)
    (hz05 : ⟪x 0 - x 1, pt5LevelW x⟫ < ⟪x 5 - x 1, pt5LevelW x⟫)
    (hcases :
      (⟪x 4 - x 1, pt5LevelW x⟫ < ⟪x 2 - x 1, pt5LevelW x⟫ ∧
        ⟪x 5 - x 1, pt5LevelW x⟫ < ⟪x 2 - x 1, pt5LevelW x⟫) ∨
      (⟪x 2 - x 1, pt5LevelW x⟫ ≤ ⟪x 4 - x 1, pt5LevelW x⟫ ∧
        ⟪x 5 - x 1, pt5LevelW x⟫ < ⟪x 2 - x 1, pt5LevelW x⟫ ∧
        (⟪x 4 - x 1, pt5LevelW x⟫ = ⟪x 2 - x 1, pt5LevelW x⟫ →
          ⟪x 6 - x 4, (x 6 - x 1) - (x 2 - x 1)⟫ ≠ 0)) ∨
      (⟪x 4 - x 1, pt5LevelW x⟫ < ⟪x 2 - x 1, pt5LevelW x⟫ ∧
        ⟪x 2 - x 1, pt5LevelW x⟫ ≤ ⟪x 5 - x 1, pt5LevelW x⟫ ∧
        (⟪x 5 - x 1, pt5LevelW x⟫ = ⟪x 2 - x 1, pt5LevelW x⟫ →
          ⟪x 5 - x 2, (x 2 - x 1) - (x 6 - x 1)⟫ ≠ 0))) :
    ¬ CoreWallE3 x F :=
  fun h3 => not_wallE_P_t5_of_levelChord F hgb_gt hgc_gt hfac hz04 hz05 hcases
    h3.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **GR2 (`E4` endpoint germ on `P.t5_21_61` via `Rim5OK`):** works at any open or boundary
window point `l0 ∈ (0, 1)` pushed into the window along `dir = ±(E1 - E0)`. -/
theorem not_wallE_P_t5_of_rim5OK_germ (F : S0xFac 9 s0x_S24 x)
    {l0 : ℝ} (hl0 : 0 < l0) (hl1 : l0 < 1)
    {dir : ℝ³} (hdir : dir = (x 6 - x 1) - (x 2 - x 1) ∨ dir = -((x 6 - x 1) - (x 2 - x 1)))
    (hfac : ∀ i : Fin 5, 0 < ⟪(wall_cellP_t5_21_61 F).fac i, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫ ∨
      (⟪(wall_cellP_t5_21_61 F).fac i, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫ = 0 ∧
        0 < ⟪(wall_cellP_t5_21_61 F).fac i, dir⟫))
    (hdep : Rim5OK ⟪x 0, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫
                   ⟪x 4, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫
                   ⟪x 6, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫
                   ⟪x 2, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫
                   ⟪x 5, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫) :
    ¬ WallE_cellP_t5_21_61 x F := by
  set w := (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)
  have hdep' : Rim5OK ⟪x (cellP.r 0), w⟫ ⟪x (cellP.r 1), w⟫ ⟪x (cellP.r 2), w⟫
      ⟪x (cellP.r 3), w⟫ ⟪x (cellP.r 4), w⟫ := by
    have hr0 : cellP.r 0 = 0 := rfl
    have hr1 : cellP.r 1 = 4 := rfl
    have hr2 : cellP.r 2 = 6 := rfl
    have hr3 : cellP.r 3 = 2 := rfl
    have hr4 : cellP.r 4 = 5 := rfl
    rw [hr0, hr1, hr2, hr3, hr4]; exact hdep
  obtain ⟨i0, L, hr⟩ := rForm5_of_rim5OK (X := fun i => x (cellP.r i)) hdep'
  exact not_wallE_P_t5_of_interior_rForm F hl0 hl1 hdir hfac i0 L (fun j => Or.inl (hr j))

/-- **GR2 (`E4` endpoint germ on `P.t5_21_61` via `ApexCert`):** rules out `WallE_cellP_t5_21_61`
at any window point `l0 ∈ (0, 1)` where an apex system `(a, m, σ)` holds strictly. -/
theorem not_wallE_P_t5_of_apex_germ (F : S0xFac 9 s0x_S24 x)
    {l0 : ℝ} (hl0 : 0 < l0) (hl1 : l0 < 1)
    {dir : ℝ³} (hdir : dir = (x 6 - x 1) - (x 2 - x 1) ∨ dir = -((x 6 - x 1) - (x 2 - x 1)))
    (hfac : ∀ i : Fin 5, 0 < ⟪(wall_cellP_t5_21_61 F).fac i, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫ ∨
      (⟪(wall_cellP_t5_21_61 F).fac i, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫ = 0 ∧
        0 < ⟪(wall_cellP_t5_21_61 F).fac i, dir⟫))
    (a m : ZMod cellP.k) (σ : ℝ) (hma : m ≠ a) (hma1 : m ≠ a + 1) (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j : {j : ZMod cellP.k // j ≠ a ∧ j ≠ a + 1 ∧ j ≠ m},
      0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) a m j,
            (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫ ∨
      (⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) a m j,
            (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫ = 0 ∧
       0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) a m j, dir⟫))
    (hd : ∀ j : {j : ZMod cellP.k // j ≠ m},
      0 < ⟪dForm (fun i => x (cellP.r i)) a m σ j, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫ ∨
      (⟪dForm (fun i => x (cellP.r i)) a m σ j, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫ = 0 ∧
       0 < ⟪dForm (fun i => x (cellP.r i)) a m σ j, dir⟫)) :
    ¬ WallE_cellP_t5_21_61 x F := by
  intro hW
  refine hW.2 a m σ hma hma1 hσ ?_
  have hE : (wall_cellP_t5_21_61 F).E0 = x 2 - x 1 ∧ (wall_cellP_t5_21_61 F).E1 = x 6 - x 1 := ⟨rfl, rfl⟩
  rcases hdir with rfl | rfl
  · refine segLet_of_interior_rise_dir _ _ _ hl0 hl1 (fun j => ?_)
    rcases j with i | (j | j)
    · simpa only [Sum.elim_inl, hE.1, hE.2] using hfac i
    · simpa only [Sum.elim_inr, Sum.elim_inl, hE.1, hE.2] using hh j
    · simpa only [Sum.elim_inr, hE.1, hE.2] using hd j
  · refine segLet_of_interior_fall_dir _ _ _ hl0 hl1 (fun j => ?_)
    rcases j with i | (j | j)
    · simpa only [Sum.elim_inl, hE.1, hE.2] using hfac i
    · simpa only [Sum.elim_inr, Sum.elim_inl, hE.1, hE.2] using hh j
    · simpa only [Sum.elim_inr, hE.1, hE.2] using hd j

/-! ## GR3: `Cp236-TwoEnd` (E5) and `0536.t4_40_46` -/

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- On any 4-cycle `X : ZMod 4 → ℝ³` and direction `w`, `rForm X i0 L` holds whenever
adjacent depths are distinct and neither opposite-edge crown (`min z0 z2 ≥ max z1 z3`
or `min z1 z3 ≥ max z0 z2`) holds. -/
theorem rForm4_of_non_crown (X : ZMod 4 → ℝ³) (w : ℝ³)
    (h01 : ⟪X 0, w⟫ ≠ ⟪X 1, w⟫) (h12 : ⟪X 1, w⟫ ≠ ⟪X 2, w⟫)
    (h23 : ⟪X 2, w⟫ ≠ ⟪X 3, w⟫) (h30 : ⟪X 3, w⟫ ≠ ⟪X 0, w⟫)
    (hnc02 : ¬ (max ⟪X 1, w⟫ ⟪X 3, w⟫ ≤ min ⟪X 0, w⟫ ⟪X 2, w⟫))
    (hnc13 : ¬ (max ⟪X 0, w⟫ ⟪X 2, w⟫ ≤ min ⟪X 1, w⟫ ⟪X 3, w⟫)) :
    ∃ (i0 : ZMod 4) (L : ℕ), ∀ j : ZMod 4, 0 < ⟪rForm X i0 L j, w⟫ := by
  have d0 := lt_or_gt_of_ne h01
  have d1 := lt_or_gt_of_ne h12
  have d2 := lt_or_gt_of_ne h23
  have d3 := lt_or_gt_of_ne h30
  rcases d0 with d0p | d0n <;> rcases d1 with d1p | d1n <;>
    rcases d2 with d2p | d2n <;> rcases d3 with d3p | d3n
  · exfalso; linarith -- (+,+,+,+)
  · refine ⟨0, 3, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨3, 3, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨0, 2, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨2, 3, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · exfalso; apply hnc13
    exact le_min (max_le d0p.le d1n.le) (max_le d3n.le d2p.le) -- (+,-,+,-)
  · refine ⟨3, 2, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨0, 1, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨1, 3, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨1, 2, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · exfalso; apply hnc02
    exact le_min (max_le d0n.le d3p.le) (max_le d1p.le d2n.le) -- (-,+,-,+)
  · refine ⟨1, 1, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨2, 2, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨2, 1, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨3, 1, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · exfalso; linarith -- (-,-,-,-)

/-- **GR3 (`Cp236-TwoEnd` single-point / germ):** at any `l0 ∈ (0, 1)` on `wall_cellCp_t7_32_36`,
non-crown depths plus open/pushed facet positivity rule out `WallE_cellCp_t7_32_36`. -/
theorem not_wallE_Cp_t7_of_non_crown (F : S0xFac 9 s0x_S24 x)
    {l0 : ℝ} (hl0 : 0 < l0) (hl1 : l0 < 1)
    {dir : ℝ³} (hdir : dir = (x 3 - x 6) - (x 3 - x 2) ∨ dir = -((x 3 - x 6) - (x 3 - x 2)))
    (hfac : ∀ i : Fin (wall_cellCp_t7_32_36 F).n, 0 < ⟪(wall_cellCp_t7_32_36 F).fac i, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ ∨
      (⟪(wall_cellCp_t7_32_36 F).fac i, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ = 0 ∧
        0 < ⟪(wall_cellCp_t7_32_36 F).fac i, dir⟫))
    (h05 : ⟪x 0, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ ≠
           ⟪x 5, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫)
    (h52 : ⟪x 5, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ ≠
           ⟪x 2, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫)
    (h26 : ⟪x 2, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ ≠
           ⟪x 6, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫)
    (h60 : ⟪x 6, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ ≠
           ⟪x 0, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫)
    (hnc02 : ¬ (max ⟪x 5, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫
                    ⟪x 6, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ ≤
                min ⟪x 0, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫
                    ⟪x 2, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫))
    (hnc56 : ¬ (max ⟪x 0, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫
                    ⟪x 2, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ ≤
                min ⟪x 5, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫
                    ⟪x 6, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫)) :
    ¬ WallE_cellCp_t7_32_36 x F := by
  let w := (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)
  have hr0 : (fun i : ZMod 4 => x (cellC'.r i)) 0 = x 0 := rfl
  have hr1 : (fun i : ZMod 4 => x (cellC'.r i)) 1 = x 5 := rfl
  have hr2 : (fun i : ZMod 4 => x (cellC'.r i)) 2 = x 2 := rfl
  have hr3 : (fun i : ZMod 4 => x (cellC'.r i)) 3 = x 6 := rfl
  obtain ⟨i0, L, hr⟩ := rForm4_of_non_crown (fun i => x (cellC'.r i)) w
    h05 h52 h26 h60 hnc02 hnc56
  have hr' : ∀ j : ZMod cellC'.k, 0 < ⟪rForm (fun i => x (cellC'.r i)) i0 L j, w⟫ := hr
  intro hW
  refine hW.1 i0 L ?_
  have hE : (wall_cellCp_t7_32_36 F).E0 = x 3 - x 2 ∧
      (wall_cellCp_t7_32_36 F).E1 = x 3 - x 6 := ⟨rfl, rfl⟩
  rcases hdir with rfl | rfl
  · refine segLet_of_interior_rise_dir _ _ _ hl0 hl1 (fun j => ?_)
    rcases j with i | j
    · simpa [hE.1, hE.2] using hfac i
    · exact Or.inl (hr' j)
  · refine segLet_of_interior_fall_dir _ _ _ hl0 hl1 (fun j => ?_)
    rcases j with i | j
    · simpa [hE.1, hE.2] using hfac i
    · exact Or.inl (hr' j)

/-- **GR3 (`Theorem Cp236-TwoEnd`, E5):** on `wall_cellCp_t7_32_36` (`E0 = x 3 - x 2`,
`E1 = x 3 - x 6`), at any interior level-chord `l_eq ∈ (0, 1)` where `z_2(w_eq) = z_6(w_eq)`
and all 5 facets are strictly positive, provided `z_0(w_eq) ≠ z_5(w_eq)`, `z_0(w_eq) ≠ z_2(w_eq)`,
and `z_5(w_eq) ≠ z_2(w_eq)`, `¬ WallE_cellCp_t7_32_36 x F` holds!
(Thus `Crown_56(W_L)` and `Crown_02(W_R)` cannot coexist across an open facet window.) -/
theorem not_wallE_Cp_t7_of_levelChord (F : S0xFac 9 s0x_S24 x)
    (hx26 : x 2 ≠ x 6)
    {l0 : ℝ} (hl0 : 0 < l0) (hl1 : l0 < 1)
    (hfac : ∀ i : Fin (wall_cellCp_t7_32_36 F).n, 0 < ⟪(wall_cellCp_t7_32_36 F).fac i, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫)
    (heq26 : ⟪x 2, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ =
             ⟪x 6, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫)
    (h05 : ⟪x 0, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ ≠
           ⟪x 5, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫)
    (h02 : ⟪x 0, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ ≠
           ⟪x 2, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫)
    (h52 : ⟪x 5, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ ≠
           ⟪x 2, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫) :
    ¬ WallE_cellCp_t7_32_36 x F := by
  set w := (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)
  set d := (x 3 - x 6) - (x 3 - x 2)
  have hd_eq : d = x 2 - x 6 := by dsimp [d]; abel
  have hd_pos : 0 < ⟪x 2 - x 6, d⟫ := by
    rw [hd_eq]; exact real_inner_self_pos.mpr (sub_ne_zero.mpr hx26)
  have hd_neg_pos : 0 < ⟪x 6 - x 2, -d⟫ := by
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_left, inner_neg_right, neg_neg]
    exact hd_pos
  have hz26_0 : ⟪x 2 - x 6, w⟫ = 0 := by rw [inner_sub_left]; linarith
  have hz62_0 : ⟪x 6 - x 2, w⟫ = 0 := by rw [inner_sub_left]; linarith
  have hE : (wall_cellCp_t7_32_36 F).E0 = x 3 - x 2 ∧
      (wall_cellCp_t7_32_36 F).E1 = x 3 - x 6 := ⟨rfl, rfl⟩
  have use_rise : ∀ (i0 : ZMod 4) (L : ℕ),
      (∀ j : ZMod 4, 0 < ⟪rForm (fun i => x (cellC'.r i)) i0 L j, w⟫ ∨
        (⟪rForm (fun i => x (cellC'.r i)) i0 L j, w⟫ = 0 ∧
         0 < ⟪rForm (fun i => x (cellC'.r i)) i0 L j, d⟫)) →
      ¬ WallE_cellCp_t7_32_36 x F := by
    intro i0 L hr hW
    refine hW.1 i0 L ?_
    refine segLet_of_interior_rise_dir _ _ _ hl0 hl1 (fun j => ?_)
    rcases j with i | j
    · simpa [hE.1, hE.2] using Or.inl (hfac i)
    · simpa [w, d, hE.1, hE.2] using hr j
  have use_fall : ∀ (i0 : ZMod 4) (L : ℕ),
      (∀ j : ZMod 4, 0 < ⟪rForm (fun i => x (cellC'.r i)) i0 L j, w⟫ ∨
        (⟪rForm (fun i => x (cellC'.r i)) i0 L j, w⟫ = 0 ∧
         0 < ⟪rForm (fun i => x (cellC'.r i)) i0 L j, -d⟫)) →
      ¬ WallE_cellCp_t7_32_36 x F := by
    intro i0 L hr hW
    refine hW.1 i0 L ?_
    refine segLet_of_interior_fall_dir _ _ _ hl0 hl1 (fun j => ?_)
    rcases j with i | j
    · simpa [hE.1, hE.2] using Or.inl (hfac i)
    · simpa [w, d, hE.1, hE.2] using hr j
  rcases lt_or_gt_of_ne h02 with h02_lt | h20_lt <;> rcases lt_or_gt_of_ne h52 with h52_lt | h25_lt
  · rcases lt_or_gt_of_ne h05 with h05_lt | h50_lt
    · refine use_fall 0 3 (fun j => ?_)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · left; change 0 < ⟪x 5 - x 0, w⟫; rw [inner_sub_left]; linarith
      · left; change 0 < ⟪x 2 - x 5, w⟫; rw [inner_sub_left]; linarith
      · right; change ⟪x 6 - x 2, w⟫ = 0 ∧ 0 < ⟪x 6 - x 2, -d⟫; exact ⟨hz62_0, hd_neg_pos⟩
      · left; change 0 < ⟪x 6 - x 0, w⟫; rw [inner_sub_left]; linarith
    · refine use_fall 1 2 (fun j => ?_)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · left; change 0 < ⟪x 0 - x 5, w⟫; rw [inner_sub_left]; linarith
      · left; change 0 < ⟪x 2 - x 5, w⟫; rw [inner_sub_left]; linarith
      · right; change ⟪x 6 - x 2, w⟫ = 0 ∧ 0 < ⟪x 6 - x 2, -d⟫; exact ⟨hz62_0, hd_neg_pos⟩
      · left; change 0 < ⟪x 6 - x 0, w⟫; rw [inner_sub_left]; linarith
  · refine use_rise 0 1 (fun j => ?_)
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · left; change 0 < ⟪x 5 - x 0, w⟫; rw [inner_sub_left]; linarith
    · left; change 0 < ⟪x 5 - x 2, w⟫; rw [inner_sub_left]; linarith
    · right; change ⟪x 2 - x 6, w⟫ = 0 ∧ 0 < ⟪x 2 - x 6, d⟫; exact ⟨hz26_0, hd_pos⟩
    · left; change 0 < ⟪x 6 - x 0, w⟫; rw [inner_sub_left]; linarith
  · refine use_fall 1 3 (fun j => ?_)
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · left; change 0 < ⟪x 0 - x 5, w⟫; rw [inner_sub_left]; linarith
    · left; change 0 < ⟪x 2 - x 5, w⟫; rw [inner_sub_left]; linarith
    · right; change ⟪x 6 - x 2, w⟫ = 0 ∧ 0 < ⟪x 6 - x 2, -d⟫; exact ⟨hz62_0, hd_neg_pos⟩
    · left; change 0 < ⟪x 0 - x 6, w⟫; rw [inner_sub_left]; linarith
  · rcases lt_or_gt_of_ne h05 with h05_lt | h50_lt
    · refine use_rise 3 2 (fun j => ?_)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · left; change 0 < ⟪x 5 - x 0, w⟫; rw [inner_sub_left]; linarith
      · left; change 0 < ⟪x 5 - x 2, w⟫; rw [inner_sub_left]; linarith
      · right; change ⟪x 2 - x 6, w⟫ = 0 ∧ 0 < ⟪x 2 - x 6, d⟫; exact ⟨hz26_0, hd_pos⟩
      · left; change 0 < ⟪x 0 - x 6, w⟫; rw [inner_sub_left]; linarith
    · refine use_rise 3 1 (fun j => ?_)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · left; change 0 < ⟪x 0 - x 5, w⟫; rw [inner_sub_left]; linarith
      · left; change 0 < ⟪x 5 - x 2, w⟫; rw [inner_sub_left]; linarith
      · right; change ⟪x 2 - x 6, w⟫ = 0 ∧ 0 < ⟪x 2 - x 6, d⟫; exact ⟨hz26_0, hd_pos⟩
      · left; change 0 < ⟪x 0 - x 6, w⟫; rw [inner_sub_left]; linarith

/-- **GR3 (`Cp236-TwoEnd` on `CoreWallE3`):** corollary ruling out `CoreWallE3`. -/
theorem not_coreWallE3_of_Cp_t7_levelChord (F : S0xFac 9 s0x_S24 x)
    (hx26 : x 2 ≠ x 6)
    {l0 : ℝ} (hl0 : 0 < l0) (hl1 : l0 < 1)
    (hfac : ∀ i : Fin (wall_cellCp_t7_32_36 F).n, 0 < ⟪(wall_cellCp_t7_32_36 F).fac i, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫)
    (heq26 : ⟪x 2, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ =
             ⟪x 6, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫)
    (h05 : ⟪x 0, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ ≠
           ⟪x 5, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫)
    (h02 : ⟪x 0, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ ≠
           ⟪x 2, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫)
    (h52 : ⟪x 5, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫ ≠
           ⟪x 2, (1 - l0) • (x 3 - x 2) + l0 • (x 3 - x 6)⟫) :
    ¬ CoreWallE3 x F :=
  fun h3 => not_wallE_Cp_t7_of_levelChord F hx26 hl0 hl1 hfac heq26 h05 h02 h52
    h3.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **GR3 (`0536.t4_40_46`):** non-crown 4-rim certificate at any `l0 ∈ (0, 1)` on
`wall_cell0536_t4_40_46` (`cell0536.r = ![0, 6, 3, 5]`). -/
theorem not_wallE_0536_t4_of_non_crown (F : S0xFac 9 s0x_S24 x)
    {l0 : ℝ} (hl0 : 0 < l0) (hl1 : l0 < 1)
    {dir : ℝ³} (hdir : dir = (x 4 - x 6) - (x 4 - x 0) ∨ dir = -((x 4 - x 6) - (x 4 - x 0)))
    (hfac : ∀ i : Fin 5, 0 < ⟪(wall_cell0536_t4_40_46 F).fac i, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ ∨
      (⟪(wall_cell0536_t4_40_46 F).fac i, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ = 0 ∧
        0 < ⟪(wall_cell0536_t4_40_46 F).fac i, dir⟫))
    (h06 : ⟪x 0, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ ≠
           ⟪x 6, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫)
    (h63 : ⟪x 6, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ ≠
           ⟪x 3, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫)
    (h35 : ⟪x 3, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ ≠
           ⟪x 5, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫)
    (h50 : ⟪x 5, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ ≠
           ⟪x 0, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫)
    (hnc03 : ¬ (max ⟪x 6, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫
                    ⟪x 5, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ ≤
                min ⟪x 0, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫
                    ⟪x 3, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫))
    (hnc65 : ¬ (max ⟪x 0, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫
                    ⟪x 3, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ ≤
                min ⟪x 6, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫
                    ⟪x 5, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫)) :
    ¬ WallE_cell0536_t4_40_46 x F := by
  let w := (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)
  have hr0 : (fun i : ZMod 4 => x (cell0536.r i)) 0 = x 0 := rfl
  have hr1 : (fun i : ZMod 4 => x (cell0536.r i)) 1 = x 6 := rfl
  have hr2 : (fun i : ZMod 4 => x (cell0536.r i)) 2 = x 3 := rfl
  have hr3 : (fun i : ZMod 4 => x (cell0536.r i)) 3 = x 5 := rfl
  obtain ⟨i0, L, hr⟩ := rForm4_of_non_crown (fun i => x (cell0536.r i)) w
    h06 h63 h35 h50 hnc03 hnc65
  have hr' : ∀ j : ZMod cell0536.k, 0 < ⟪rForm (fun i => x (cell0536.r i)) i0 L j, w⟫ := hr
  intro hW
  refine hW.1 i0 L ?_
  have hE : (wall_cell0536_t4_40_46 F).E0 = x 4 - x 0 ∧
      (wall_cell0536_t4_40_46 F).E1 = x 4 - x 6 := ⟨rfl, rfl⟩
  rcases hdir with rfl | rfl
  · refine segLet_of_interior_rise_dir _ _ _ hl0 hl1 (fun j => ?_)
    rcases j with i | j
    · simpa [hE.1, hE.2] using hfac i
    · exact Or.inl (hr' j)
  · refine segLet_of_interior_fall_dir _ _ _ hl0 hl1 (fun j => ?_)
    rcases j with i | j
    · simpa [hE.1, hE.2] using hfac i
    · exact Or.inl (hr' j)

/-! ## Satisfiability Examples (Carbon A93 rational test points) -/

/-- Rational satisfiability example for `P126-LevelChord` (`q93_p126_inLevel` geometry:
`e1 = 0`, `g_a = g_b = g_c = 1`, `G_ab = G_ac = G_bc = 0`, `l_= = 1/2`, Case L1). -/
example :
    let e0 : ℝ³ := !₂[1, 0, 0]
    let e2 : ℝ³ := !₂[0, 1, 0]
    let e6 : ℝ³ := !₂[0, 0, 1]
    let x4 : ℝ³ := !₂[4/5, 1/10, 4/5]
    let x5 : ℝ³ := !₂[4/5, 3/5, 1/5]
    let x : Fin 7 → ℝ³ := ![e0, 0, e2, !₂[1/2, 123/100, 29/25], x4, x5, e6]
    0 < ⟪x 4 - x 0, pt5LevelW x⟫ ∧ 0 < ⟪x 5 - x 0, pt5LevelW x⟫ ∧
    ⟪x 4 - x 1, pt5LevelW x⟫ < ⟪x 2 - x 1, pt5LevelW x⟫ ∧
    ⟪x 5 - x 1, pt5LevelW x⟫ < ⟪x 2 - x 1, pt5LevelW x⟫ := by
  intro e0 e2 e6 x4 x5 x
  have hx0 : x 0 = e0 := rfl
  have hx1 : x 1 = 0 := rfl
  have hx2 : x 2 = e2 := rfl
  have hx4 : x 4 = x4 := rfl
  have hx5 : x 5 = x5 := rfl
  have hx6 : x 6 = e6 := rfl
  dsimp only [pt5LevelW, pt5LevelL]
  rw [hx0, hx1, hx2, hx4, hx5, hx6]
  simp only [e0, e2, e6, x4, x5, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three, Fin.isValue]
  norm_num

end Minimality.T24.Cell
