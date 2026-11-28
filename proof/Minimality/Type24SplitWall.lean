module

public import Minimality.Type24WallsTwin

/-!
# Type24SplitWall: Lemma 0 (`SplitFamily` is the failure of four walls, Task GI)

Formalizes Carbon A91 ("Lemma 0"):
* **GI1 (`split_imp_not_wallE`, `splitTwin_imp_not_wallE`):**
  - On `CbarIn x` and `InI5 x x0`, `SplitFamily F x0` implies
    `¬ WallE_cellA0_t2_20_50 x F ∨ ¬ WallE_cellB0_t2_20_50 x F` (from `S6m`/`S3m` for `cellA0`,
    and `S6p`/`S4p`/`S3p` for `cellB0`), via the affine reparametrization
    `(1 - l) • (x 2 - x 0) + l • (x 5 - x 0) = α • uB x x0` (`0 < l < 1`, `0 < α`).
  - On `CbarIn x` and `InI5 (x ∘ Sym.pi24) x0`, `SplitFamilyTwin F x0` implies
    `¬ SymWallE_cellA0_t2_20_50 x F ∨ ¬ WallE_cellB0_t4_40_60 x F` (using
    `wallE_unsymCellWall` for `cellA0` and `twin_sd_cellB0_t2_20_50'` via `wallE_selfDual_iff`
    for `cellB0`).
* **GI2 (`CellCoverEmptyAll2T`):**
  - Strengthens `CellCoverEmptyAll2S` by dropping the `CellCoverResidue` / off-Split
    hypothesis: `CellCoverEmptyAll2T := ∀ x F, CbarIn x → OB1 x → ¬ AllWallE2S x F`.
  - Proves `cellCoverEmptyAll2S_of_T`, `not_holeLeaf_of_cellCoverEmptyAll2T`, and
    `openOB1_of_cellCoverEmptyAll2T`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-! ## Affine reparametrization of `uB x x0` on the `t2` wall `[x 2 - x 0, x 5 - x 0]` -/

private lemma uB_on_t2_wall (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {x0 : ℝ} (hI : InI5 x x0) :
    ∃ l α : ℝ, 0 < l ∧ l < 1 ∧ 0 < α ∧
      (1 - l) • (x 2 - x 0) + l • (x 5 - x 0) = α • uB x x0 := by
  have T := Minimality.T24.M4.type24OfFac F
  obtain ⟨hx0, hx1, hI5⟩ := hI
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hω5 : 0 < omega5 x := hC.2.2.1
  have hnum : 0 < oblX0 x 5 + oblX2 x 5 - 1 := by
    have hdef : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
      simp only [omega5]; field_simp [hc5.ne']
    rw [← hdef]; exact mul_pos hω5 hc5
  let den : ℝ := (oblX0 x 5 - 1 + oblX2 x 5 * x0) + (1 - x0)
  have hden_pos : 0 < den := by dsimp [den]; linarith
  let l : ℝ := (1 - x0) / den
  let α : ℝ := (oblX0 x 5 + oblX2 x 5 - 1) / den
  refine ⟨l, α, div_pos (by linarith) hden_pos, ?_, div_pos hnum hden_pos, ?_⟩
  · rw [div_lt_one hden_pos]; dsimp [den]; linarith
  · have h5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
        oblX6 x 5 • (x 6 - x 1) := by
      rw [T.rep 5]; abel
    have h50 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
        oblX6 x 5 • (x 6 - x 1) := by
      have e : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by module
      rw [e, h5]; module
    have h20 : x 2 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) := by module
    have huB : uB x x0 = (-x0) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) +
        ((1 - x0) / omega5 x) • (x 6 - x 1) := rfl
    rw [h50, h20, huB]
    have c0 : -(1 - l) + l * (oblX0 x 5 - 1) = α * (-x0) := by
      have h1 : -(1 - l) + l * (oblX0 x 5 - 1) =
          (-(den - (1 - x0)) + (1 - x0) * (oblX0 x 5 - 1)) / den := by
        dsimp [l]; field_simp [hden_pos.ne']
      rw [h1]; dsimp [α, den]; ring_nf
    have c2 : (1 - l) + l * oblX2 x 5 = α * 1 := by
      have h1 : (1 - l) + l * oblX2 x 5 = ((den - (1 - x0)) + (1 - x0) * oblX2 x 5) / den := by
        dsimp [l]; field_simp [hden_pos.ne']
      rw [h1]; dsimp [α, den]; ring_nf
    have c6 : l * oblX6 x 5 = α * ((1 - x0) / omega5 x) := by
      have hdef : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
        simp only [omega5]; field_simp [hc5.ne']
      dsimp [l, α]
      rw [div_mul_eq_mul_div, div_mul_div_comm, div_eq_div_iff hden_pos.ne' (mul_ne_zero hden_pos.ne' hω5.ne')]
      calc (1 - x0) * oblX6 x 5 * (den * omega5 x)
          = (1 - x0) * (omega5 x * oblX6 x 5) * den := by ring
        _ = (oblX0 x 5 + oblX2 x 5 - 1) * (1 - x0) * den := by rw [hdef]; ring
    calc (1 - l) • ((-1 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1)) +
          l • ((oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1))
        = (-(1 - l) + l * (oblX0 x 5 - 1)) • (x 0 - x 1) +
          ((1 - l) + l * oblX2 x 5) • (x 2 - x 1) +
          (l * oblX6 x 5) • (x 6 - x 1) := by module
      _ = (α * (-x0)) • (x 0 - x 1) + (α * 1) • (x 2 - x 1) +
          (α * ((1 - x0) / omega5 x)) • (x 6 - x 1) := by rw [c0, c2, c6]
      _ = α • ((-x0) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) +
          ((1 - x0) / omega5 x) • (x 6 - x 1)) := by module

/-! ## Rim scalar and `hForm` / `dForm` identities -/

private lemma cellRimScalar_A0 (x : Fin 7 → ℝ³) :
    cellRimScalar cellA0 0 4 5 0 x = -det24 x := by
  have hU : (5 : Fin 9) ∈ cellA0.U := by decide
  have r0 : cellA0.r 0 = 1 := rfl
  have r1 : cellA0.r (0 + 1) = 2 := rfl
  have r4 : cellA0.r 4 = 6 := rfl
  simp only [cellRimScalar, hU, ↓reduceIte, r0, r1, r4]
  have e : det24 x = Split.det3 (x 2 - x 1) (x 6 - x 1) (x 0 - x 1) := by
    simp only [det24, vol3, Split.det3, PiLp.sub_apply]; ring
  rw [e]

private lemma cellRimScalar_B0 (x : Fin 7 → ℝ³) :
    cellRimScalar cellB0 0 5 5 0 x = -det24 x := by
  have hU : (5 : Fin 9) ∈ cellB0.U := by decide
  have r0 : cellB0.r 0 = 1 := rfl
  have r1 : cellB0.r (0 + 1) = 2 := rfl
  have r5 : cellB0.r 5 = 6 := rfl
  simp only [cellRimScalar, hU, ↓reduceIte, r0, r1, r5]
  have e : det24 x = Split.det3 (x 2 - x 1) (x 6 - x 1) (x 0 - x 1) := by
    simp only [det24, vol3, Split.det3, PiLp.sub_apply]; ring
  rw [e]

private lemma inner_hForm_uB (F : S0xFac 9 s0x_S24 x) (c : Cell24)
    (hr0 : c.r 0 = 1) (hr1 : c.r (0 + 1) = 2) (x0 : ℝ) (m : ZMod c.k)
    (j : {j : ZMod c.k // j ≠ 0 ∧ j ≠ 0 + 1 ∧ j ≠ m}) :
    ⟪hForm (fun i => x (c.r i)) (-det24 x) 0 m j, uB x x0⟫ =
      det24 x ^ 2 * (Hh x x0 ((1 - x0) / omega5 x) (c.r m) -
        Hh x x0 ((1 - x0) / omega5 x) (c.r j.1)) := by
  simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner, hr0, hr1]
  have edet : Split.det3 (x (c.r j.1) - x (c.r m)) (x 2 - x 1) (uB x x0) =
      Split.det3 (x (c.r j.1) - x 1) (x 2 - x 1) (uB x x0) -
        Split.det3 (x (c.r m) - x 1) (x 2 - x 1) (uB x x0) := by
    simp only [Split.det3, PiLp.sub_apply]; ring
  rw [edet, Split.det3_eq_minimality, Split.det3_eq_minimality]
  unfold uB
  rw [det3_height F x0 _ (c.r j.1), det3_height F x0 _ (c.r m)]
  ring

private lemma det24_sq_pos (F : S0xFac 9 s0x_S24 x) : 0 < det24 x ^ 2 := by
  have hne : det24 x ≠ 0 := (Minimality.T24.M4.type24OfFac F).det_ne
  positivity

private lemma segLet_scale_uB {ι : Type*} [Fintype ι] (n : ι → ℝ³) (E0 E1 u : ℝ³)
    {l α : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hα : 0 < α)
    (heq : (1 - l) • E0 + l • E1 = α • u) (hu : ∀ i, 0 < ⟪n i, u⟫) :
    SegLet n E0 E1 := by
  rw [segLet_iff]
  refine ⟨l, hl0, hl1, fun i => ?_⟩
  rw [heq, real_inner_smul_right]
  exact mul_pos hα (hu i)

/-! ## Individual system implications (`S6m`, `S3m`, `S6p`, `S4p`, `S3p`) -/

private lemma s6m_not_wallE (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {x0 : ℝ} (hI : InI5 x x0)
    (h : S6m F x0) : ¬ WallE_cellA0_t2_20_50 x F := by
  obtain ⟨h6, h8, hH3, hH5, hz6, hz62, hz65, hz63⟩ := h
  obtain ⟨l, α, hl0, hl1, hα, heq⟩ := uB_on_t2_wall F hC hI
  have hb := facets_base F hC hI
  intro hW
  apply hW.2 0 4 (-1) (by decide) (by decide) (Or.inr rfl)
  refine segLet_scale_uB _ _ _ (uB x x0) hl0 hl1 hα heq (fun i => ?_)
  rcases i with i | (j | j)
  · fin_cases i
    · exact (hb 5 (by decide)).2.2.2.2.1 rfl
    · exact (hb 7 (by decide)).2.2.2.2.2 rfl
    · change 0 < ⟪-F.N 8, uB x x0⟫; rw [inner_neg_left]; linarith
  · simp only [Sum.elim_inr, Sum.elim_inl]
    rw [cellRimScalar_A0, inner_hForm_uB F cellA0 rfl rfl]
    have hdet := det24_sq_pos F
    rcases j with ⟨j, hj0, hj1, hj4⟩
    have hj : j = 2 ∨ j = 3 := by revert hj0 hj1 hj4; revert j; decide
    rcases hj with rfl | rfl <;> (try rw [show cellA0.r 2 = 5 from rfl]) <;> (try rw [show cellA0.r 3 = 3 from rfl]) <;> (try rw [show cellA0.r 4 = 6 from rfl])
    · have : Hh x x0 ((1 - x0) / omega5 x) 6 = x0 := Hh_six F _ _
      nlinarith
    · have : Hh x x0 ((1 - x0) / omega5 x) 6 = x0 := Hh_six F _ _
      nlinarith
  · rcases j with ⟨j, hj4⟩
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert hj4; revert j; decide
    rcases hj with rfl | rfl | rfl | rfl <;> simp only [Sum.elim_inr, dForm]
    · split_ifs with hlt
      · exact absurd hlt (by decide)
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz6
        change 0 < -(⟪x 1, uB x x0⟫ - ⟪x 6, uB x x0⟫); linarith
    · split_ifs with hlt
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz62
        change 0 < -(⟪x 6, uB x x0⟫ - ⟪x 2, uB x x0⟫); linarith
      · exact absurd (by decide) hlt
    · split_ifs with hlt
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz65
        change 0 < -(⟪x 6, uB x x0⟫ - ⟪x 5, uB x x0⟫); linarith
      · exact absurd (by decide) hlt
    · split_ifs with hlt
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz63
        change 0 < -(⟪x 6, uB x x0⟫ - ⟪x 3, uB x x0⟫); linarith
      · exact absurd (by decide) hlt

private lemma s3m_not_wallE (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {x0 : ℝ} (hI : InI5 x x0)
    (h : S3m F x0) : ¬ WallE_cellA0_t2_20_50 x F := by
  obtain ⟨h6, h8, hH6, hH5, hz3, hz63, hz32, hz35⟩ := h
  obtain ⟨l, α, hl0, hl1, hα, heq⟩ := uB_on_t2_wall F hC hI
  have hb := facets_base F hC hI
  intro hW
  apply hW.2 0 3 (-1) (by decide) (by decide) (Or.inr rfl)
  refine segLet_scale_uB _ _ _ (uB x x0) hl0 hl1 hα heq (fun i => ?_)
  rcases i with i | (j | j)
  · fin_cases i
    · exact (hb 5 (by decide)).2.2.2.2.1 rfl
    · exact (hb 7 (by decide)).2.2.2.2.2 rfl
    · change 0 < ⟪-F.N 8, uB x x0⟫; rw [inner_neg_left]; linarith
  · simp only [Sum.elim_inr, Sum.elim_inl]
    rw [cellRimScalar_A0, inner_hForm_uB F cellA0 rfl rfl]
    have hdet := det24_sq_pos F
    rcases j with ⟨j, hj0, hj1, hj3⟩
    have hj : j = 2 ∨ j = 4 := by revert hj0 hj1 hj3; revert j; decide
    rcases hj with rfl | rfl <;> (try rw [show cellA0.r 2 = 5 from rfl]) <;> (try rw [show cellA0.r 3 = 3 from rfl]) <;> (try rw [show cellA0.r 4 = 6 from rfl])
    · have h0 : Hh x x0 ((1 - x0) / omega5 x) (cellA0.r 2) < Hh x x0 ((1 - x0) / omega5 x) (cellA0.r 3) := hH5
      nlinarith
    · have h4 : Hh x x0 ((1 - x0) / omega5 x) 6 = x0 := Hh_six F _ _
      nlinarith
  · rcases j with ⟨j, hj3⟩
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 := by revert hj3; revert j; decide
    rcases hj with rfl | rfl | rfl | rfl <;> simp only [Sum.elim_inr, dForm]
    · split_ifs with hlt
      · exact absurd hlt (by decide)
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz3
        change 0 < -(⟪x 1, uB x x0⟫ - ⟪x 3, uB x x0⟫); linarith
    · split_ifs with hlt
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz32
        change 0 < -(⟪x 3, uB x x0⟫ - ⟪x 2, uB x x0⟫); linarith
      · exact absurd (by decide) hlt
    · split_ifs with hlt
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz35
        change 0 < -(⟪x 3, uB x x0⟫ - ⟪x 5, uB x x0⟫); linarith
      · exact absurd (by decide) hlt
    · split_ifs with hlt
      · exact absurd hlt (by decide)
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz63
        change 0 < -(⟪x 6, uB x x0⟫ - ⟪x 3, uB x x0⟫); linarith

private lemma s6p_not_wallE (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {x0 : ℝ} (hI : InI5 x x0)
    (h : S6p F x0) : ¬ WallE_cellB0_t2_20_50 x F := by
  obtain ⟨h6, h8, hH3, hH4, hH5, hz6, hz62, hz65, hz63, hz64⟩ := h
  obtain ⟨l, α, hl0, hl1, hα, heq⟩ := uB_on_t2_wall F hC hI
  have hb := facets_base F hC hI
  intro hW
  apply hW.2 0 5 (-1) (by decide) (by decide) (Or.inr rfl)
  refine segLet_scale_uB _ _ _ (uB x x0) hl0 hl1 hα heq (fun i => ?_)
  rcases i with i | (j | j)
  · fin_cases i
    · exact (hb 5 (by decide)).2.2.2.2.1 rfl
    · exact (hb 7 (by decide)).2.2.2.2.2 rfl
    · exact h8
  · simp only [Sum.elim_inr, Sum.elim_inl]
    rw [cellRimScalar_B0, inner_hForm_uB F cellB0 rfl rfl]
    have hdet := det24_sq_pos F
    rcases j with ⟨j, hj0, hj1, hj5⟩
    have hj : j = 2 ∨ j = 3 ∨ j = 4 := by revert hj0 hj1 hj5; revert j; decide
    rcases hj with rfl | rfl | rfl <;> (try rw [show cellB0.r 2 = 5 from rfl]) <;> (try rw [show cellB0.r 3 = 3 from rfl]) <;> (try rw [show cellB0.r 4 = 4 from rfl]) <;> (try rw [show cellB0.r 5 = 6 from rfl])
    · have h5 : Hh x x0 ((1 - x0) / omega5 x) 6 = x0 := Hh_six F _ _
      nlinarith
    · have h5 : Hh x x0 ((1 - x0) / omega5 x) 6 = x0 := Hh_six F _ _
      nlinarith
    · have h5 : Hh x x0 ((1 - x0) / omega5 x) 6 = x0 := Hh_six F _ _
      nlinarith
  · rcases j with ⟨j, hj5⟩
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by revert hj5; revert j; decide
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp only [Sum.elim_inr, dForm]
    · split_ifs with hlt
      · exact absurd hlt (by decide)
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz6
        change 0 < -(⟪x 1, uB x x0⟫ - ⟪x 6, uB x x0⟫); linarith
    · split_ifs with hlt
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz62
        change 0 < -(⟪x 6, uB x x0⟫ - ⟪x 2, uB x x0⟫); linarith
      · exact absurd (by decide) hlt
    · split_ifs with hlt
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz65
        change 0 < -(⟪x 6, uB x x0⟫ - ⟪x 5, uB x x0⟫); linarith
      · exact absurd (by decide) hlt
    · split_ifs with hlt
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz63
        change 0 < -(⟪x 6, uB x x0⟫ - ⟪x 3, uB x x0⟫); linarith
      · exact absurd (by decide) hlt
    · split_ifs with hlt
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz64
        change 0 < -(⟪x 6, uB x x0⟫ - ⟪x 4, uB x x0⟫); linarith
      · exact absurd (by decide) hlt

private lemma s4p_not_wallE (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {x0 : ℝ} (hI : InI5 x x0)
    (h : S4p F x0) : ¬ WallE_cellB0_t2_20_50 x F := by
  obtain ⟨h6, h8, hH6, hH3, hH5, hz4, hz64, hz42, hz45, hz43⟩ := h
  obtain ⟨l, α, hl0, hl1, hα, heq⟩ := uB_on_t2_wall F hC hI
  have hb := facets_base F hC hI
  intro hW
  apply hW.2 0 4 (-1) (by decide) (by decide) (Or.inr rfl)
  refine segLet_scale_uB _ _ _ (uB x x0) hl0 hl1 hα heq (fun i => ?_)
  rcases i with i | (j | j)
  · fin_cases i
    · exact (hb 5 (by decide)).2.2.2.2.1 rfl
    · exact (hb 7 (by decide)).2.2.2.2.2 rfl
    · exact h8
  · simp only [Sum.elim_inr, Sum.elim_inl]
    rw [cellRimScalar_B0, inner_hForm_uB F cellB0 rfl rfl]
    have hdet := det24_sq_pos F
    rcases j with ⟨j, hj0, hj1, hj4⟩
    have hj : j = 2 ∨ j = 3 ∨ j = 5 := by revert hj0 hj1 hj4; revert j; decide
    rcases hj with rfl | rfl | rfl <;> (try rw [show cellB0.r 2 = 5 from rfl]) <;> (try rw [show cellB0.r 3 = 3 from rfl]) <;> (try rw [show cellB0.r 4 = 4 from rfl]) <;> (try rw [show cellB0.r 5 = 6 from rfl])
    · nlinarith
    · nlinarith
    · have h5 : Hh x x0 ((1 - x0) / omega5 x) 6 = x0 := Hh_six F _ _
      nlinarith
  · rcases j with ⟨j, hj4⟩
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 := by revert hj4; revert j; decide
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp only [Sum.elim_inr, dForm]
    · split_ifs with hlt
      · exact absurd hlt (by decide)
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz4
        change 0 < -(⟪x 1, uB x x0⟫ - ⟪x 4, uB x x0⟫); linarith
    · split_ifs with hlt
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz42
        change 0 < -(⟪x 4, uB x x0⟫ - ⟪x 2, uB x x0⟫); linarith
      · exact absurd (by decide) hlt
    · split_ifs with hlt
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz45
        change 0 < -(⟪x 4, uB x x0⟫ - ⟪x 5, uB x x0⟫); linarith
      · exact absurd (by decide) hlt
    · split_ifs with hlt
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz43
        change 0 < -(⟪x 4, uB x x0⟫ - ⟪x 3, uB x x0⟫); linarith
      · exact absurd (by decide) hlt
    · split_ifs with hlt
      · exact absurd hlt (by decide)
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz64
        change 0 < -(⟪x 6, uB x x0⟫ - ⟪x 4, uB x x0⟫); linarith

private lemma s3p_not_wallE (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {x0 : ℝ} (hI : InI5 x x0)
    (h : S3p F x0) : ¬ WallE_cellB0_t2_20_50 x F := by
  obtain ⟨h6, h8, hH6, hH5, hH4, hz3, hz63, hz43, hz32, hz35⟩ := h
  obtain ⟨l, α, hl0, hl1, hα, heq⟩ := uB_on_t2_wall F hC hI
  have hb := facets_base F hC hI
  intro hW
  apply hW.2 0 3 (-1) (by decide) (by decide) (Or.inr rfl)
  refine segLet_scale_uB _ _ _ (uB x x0) hl0 hl1 hα heq (fun i => ?_)
  rcases i with i | (j | j)
  · fin_cases i
    · exact (hb 5 (by decide)).2.2.2.2.1 rfl
    · exact (hb 7 (by decide)).2.2.2.2.2 rfl
    · exact h8
  · simp only [Sum.elim_inr, Sum.elim_inl]
    rw [cellRimScalar_B0, inner_hForm_uB F cellB0 rfl rfl]
    have hdet := det24_sq_pos F
    rcases j with ⟨j, hj0, hj1, hj3⟩
    have hj : j = 2 ∨ j = 4 ∨ j = 5 := by revert hj0 hj1 hj3; revert j; decide
    rcases hj with rfl | rfl | rfl <;> (try rw [show cellB0.r 2 = 5 from rfl]) <;> (try rw [show cellB0.r 3 = 3 from rfl]) <;> (try rw [show cellB0.r 4 = 4 from rfl]) <;> (try rw [show cellB0.r 5 = 6 from rfl])
    · nlinarith
    · nlinarith
    · have h5 : Hh x x0 ((1 - x0) / omega5 x) 6 = x0 := Hh_six F _ _
      nlinarith
  · rcases j with ⟨j, hj3⟩
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 := by revert hj3; revert j; decide
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp only [Sum.elim_inr, dForm]
    · split_ifs with hlt
      · exact absurd hlt (by decide)
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz3
        change 0 < -(⟪x 1, uB x x0⟫ - ⟪x 3, uB x x0⟫); linarith
    · split_ifs with hlt
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz32
        change 0 < -(⟪x 3, uB x x0⟫ - ⟪x 2, uB x x0⟫); linarith
      · exact absurd (by decide) hlt
    · split_ifs with hlt
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz35
        change 0 < -(⟪x 3, uB x x0⟫ - ⟪x 5, uB x x0⟫); linarith
      · exact absurd (by decide) hlt
    · split_ifs with hlt
      · exact absurd hlt (by decide)
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz43
        change 0 < -(⟪x 4, uB x x0⟫ - ⟪x 3, uB x x0⟫); linarith
    · split_ifs with hlt
      · exact absurd hlt (by decide)
      · simp only [neg_smul, one_smul]; rw [inner_neg_left, inner_sub_left]
        simp only [zz, inner_sub_left] at hz63
        change 0 < -(⟪x 6, uB x x0⟫ - ⟪x 3, uB x x0⟫); linarith

/-! ## GI1: `split_imp_not_wallE` and `splitTwin_imp_not_wallE` -/

/-- **Lemma 0 (`split_imp_not_wallE`):** `SplitFamily F x0` at `x0 ∈ InI5` implies the failure
of `WallE` on `cellA0.t2` or `cellB0.t2`. -/
theorem split_imp_not_wallE (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {x0 : ℝ} (hI : InI5 x x0)
    (h : SplitFamily F x0) :
    ¬ WallE_cellA0_t2_20_50 x F ∨ ¬ WallE_cellB0_t2_20_50 x F := by
  rcases h with h | h | h | h | h
  · exact Or.inl (s6m_not_wallE F hC hI h)
  · exact Or.inr (s6p_not_wallE F hC hI h)
  · exact Or.inr (s4p_not_wallE F hC hI h)
  · exact Or.inl (s3m_not_wallE F hC hI h)
  · exact Or.inr (s3p_not_wallE F hC hI h)

/-- Public re-proof of `twin_sd_cellB0_t2_20_50` via `wallE_selfDual_iff`. -/
theorem twin_sd_cellB0_t2_20_50' {F : S0xFac 9 s0x_S24 x}
    (h : WallE_cellB0_t4_40_60 x F) : WallE_cellB0_t2_20_50 (x ∘ Sym.pi24) (Sym.sym24 F) := by
  refine (wallE_selfDual_iff F cellB0 (by decide) (by decide)
    (wall_cellB0_t2_20_50 (Sym.sym24 F)) (wall_cellB0_t4_40_60 F)
    (Or.inr ⟨rfl, rfl⟩) (fun w => ?_)
    (fun _ hc _ _ hrim => cellRhoOf (Sym.sym24 F) cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc hrim)
    (fun _ hc _ _ hrim => cellRhoOf F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc hrim)).2 h
  have hn1 : (wall_cellB0_t2_20_50 (Sym.sym24 F)).n = 3 := rfl
  have hn2 : (wall_cellB0_t4_40_60 F).n = 3 := rfl
  constructor
  · intro hw ⟨i, hi⟩
    have hi' : i < 3 := hn2 ▸ hi
    have h0 := hw (Fin.cast hn1.symm 0)
    have h1 := hw (Fin.cast hn1.symm 1)
    have h2 := hw (Fin.cast hn1.symm 2)
    change 0 < ⟪F.N 5, w⟫ at h0
    change 0 < ⟪F.N 7, w⟫ at h1
    change 0 < ⟪F.N 6, w⟫ at h2
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact h0
    · exact h2
    · exact h1
  · intro hw ⟨i, hi⟩
    have hi' : i < 3 := hn1 ▸ hi
    have h0 := hw (Fin.cast hn2.symm 0)
    have h1 := hw (Fin.cast hn2.symm 1)
    have h2 := hw (Fin.cast hn2.symm 2)
    change 0 < ⟪F.N 5, w⟫ at h0
    change 0 < ⟪F.N 6, w⟫ at h1
    change 0 < ⟪F.N 7, w⟫ at h2
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact h0
    · exact h2
    · exact h1

/-- **Lemma 0 (twin):** `SplitFamilyTwin F x0` at `x0 ∈ InI5 (x ∘ π_24)` implies the failure of
`SymWallE_cellA0_t2_20_50` or `WallE_cellB0_t4_40_60`. -/
theorem splitTwin_imp_not_wallE (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {x0 : ℝ}
    (hI : InI5 (x ∘ Sym.pi24) x0) (h : SplitFamilyTwin F x0) :
    ¬ SymWallE_cellA0_t2_20_50 x F ∨ ¬ WallE_cellB0_t4_40_60 x F := by
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  rcases split_imp_not_wallE (Sym.sym24 F) hC' hI h with hA | hB
  · exact Or.inl (fun hS => hA hS)
  · exact Or.inr (fun hW => hB (twin_sd_cellB0_t2_20_50' hW))

/-! ## GI2: `CellCoverEmptyAll2T` (no off-Split hypothesis) and chain to `OpenOB1` -/

/-- **[OPEN] `CellCoverEmptyAll2T`**: on `CbarIn` and `OB1`, `AllWallE2S x F` fails (no
`CellCoverResidue` / off-Split hypothesis needed). -/
def CellCoverEmptyAll2T : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → ¬ AllWallE2S x F

/-- `CellCoverEmptyAll2T` implies `CellCoverEmptyAll2S L` for every cell list `L`. -/
theorem cellCoverEmptyAll2S_of_T (L : List Cell24) (hT : CellCoverEmptyAll2T) :
    CellCoverEmptyAll2S L :=
  fun x F hC hO hA _ => hT x F hC hO hA

/-- `CellCoverEmptyAll2T` rules out the generic hole `HoleLeaf` on `OB1`. -/
theorem not_holeLeaf_of_cellCoverEmptyAll2T (hT : CellCoverEmptyAll2T) (x : Fin 7 → ℝ³)
    (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) : ¬ HoleLeaf x F :=
  not_holeLeaf_of_cellCoverEmptyAll2S (cellCoverEmptyAll2S_of_T cells28 hT) x F hO

/-- `CellCoverEmptyAll2T → Stmt.OpenOB1`. -/
theorem openOB1_of_cellCoverEmptyAll2T (hT : CellCoverEmptyAll2T) : OpenOB1 :=
  openOB1_of_cellCoverEmptyAll2S (cellCoverEmptyAll2S_of_T cells28 hT)

end Minimality.T24.Cell
