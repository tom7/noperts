module

public import Minimality.Type24OffOB1IK0D

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: Farkas certificates for three `E12View` rim letters on the K0 tie (job K0FARKAS)

nopert229 notes/RESMAP-OFFOB1.md section K0FARKAS.

In the frame at `1` (`e0 = x 0 - x 1`, `e2 = x 2 - x 1`, `e6 = x 6 - x 1`, `x v - x 1 = a_v e0 + b_v e2 + c_v e6`)
the `E12View` heights are `ψ v - ψ 1 = a_v g + b_v p + c_v m` with `g = ⟪e0, e2⟫`, `p = |e2|²`, `m = ⟪e6, e2⟫`.
An exact LP over the metric at fixed affine data (tools/genleaves/runs/k0farkas/k0lp.cc) found, wherever the rim
letters `6 < 3`, `6 < 4`, `4 < 3` are implied on the `g ≥ 0` half of the tie, ONE certificate each, using only
`g ≥ 0`, `p > 0` and `m ≤ p` (`0` below `2` along `x 2 - x 6` on the tie):
* `ψ 3 - ψ 6 = a3 g + (b3 + c3 - 1) p + (1 - c3) (p - m)` (`b3 + c3 > 1` is `CbarIn`; needs `c3 ≤ 1`);
* `ψ 4 - ψ 6 = a4 g + (b4 + c4 - 1) p + (1 - c4) (p - m)` (needs `b4 + c4 > 1`, `c4 ≤ 1`);
* `ψ 3 - ψ 4 = (a3 - a4) g + (σ3 - σ4) p + (c4 - c3) (p - m)` (needs `a4 ≤ a3`, `σ4 < σ3`, `c3 ≤ c4`).
The letter `0 < 5` has NO such certificate (LP and PD cuts: feasible at every sampled affine point; the PD witnesses
are closed by the e26 view, a quadratic letter on the tie).  So `K0E12GRes` narrows `K0S3TieRes`: on `g ≥ 0`,
`m ≤ p` a failing `E12View` letter is `0 < 5`, or one of the three with its affine side condition false.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0E

/-- `E12View` height differences in the frame at `1` (`ψ v = ⟪x v, x 2 - x 1⟫`). -/
theorem e12_dpsi (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    ⟪x v, x 2 - x 1⟫ - ⟪x 1, x 2 - x 1⟫ = oblX0 x v * ⟪x 0 - x 1, x 2 - x 1⟫ +
      oblX2 x v * ⟪x 2 - x 1, x 2 - x 1⟫ + oblX6 x v * ⟪x 6 - x 1, x 2 - x 1⟫ := by
  rw [← rep_inner F v, inner_sub_left]

theorem e12_dpsi6 : ⟪x 6, x 2 - x 1⟫ - ⟪x 1, x 2 - x 1⟫ = ⟪x 6 - x 1, x 2 - x 1⟫ := by
  rw [inner_sub_left]

theorem e12_p_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ :=
  real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd ((M4.type24OfFac F).inj h) (by decide))

/-- **`K0F36`: `6` below `3` along `x 2 - x 1`** from `g ≥ 0`, `m ≤ p`, `b3 + c3 > 1`, `c3 ≤ 1` (certificate
`a3 g + (b3 + c3 - 1) p + (1 - c3) (p - m)`). -/
theorem e12_63_of (F : S0xFac 9 s0x_S24 x) (hg : 0 ≤ ⟪x 0 - x 1, x 2 - x 1⟫)
    (hmp : ⟪x 6 - x 1, x 2 - x 1⟫ ≤ ⟪x 2 - x 1, x 2 - x 1⟫) (h3 : 1 < oblX2 x 3 + oblX6 x 3)
    (hc3 : oblX6 x 3 ≤ 1) : ⟪x 6, x 2 - x 1⟫ < ⟪x 3, x 2 - x 1⟫ := by
  have ha3 : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (by decide)
  have r3 := e12_dpsi F 3
  have r6 := e12_dpsi6 (x := x)
  have hp := e12_p_pos F
  nlinarith [mul_nonneg ha3.le hg, mul_pos (by linarith : (0 : ℝ) < oblX2 x 3 + oblX6 x 3 - 1) hp,
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - oblX6 x 3) (by linarith : (0 : ℝ) ≤
      ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 6 - x 1, x 2 - x 1⟫)]

/-- **`K0F46`: `6` below `4` along `x 2 - x 1`** from `g ≥ 0`, `m ≤ p`, `b4 + c4 > 1`, `c4 ≤ 1`. -/
theorem e12_64_of (F : S0xFac 9 s0x_S24 x) (hg : 0 ≤ ⟪x 0 - x 1, x 2 - x 1⟫)
    (hmp : ⟪x 6 - x 1, x 2 - x 1⟫ ≤ ⟪x 2 - x 1, x 2 - x 1⟫) (h4 : 1 < oblX2 x 4 + oblX6 x 4)
    (hc4 : oblX6 x 4 ≤ 1) : ⟪x 6, x 2 - x 1⟫ < ⟪x 4, x 2 - x 1⟫ := by
  have ha4 : 0 < oblX0 x 4 := (M4.type24OfFac F).X0_pos (by decide)
  have r4 := e12_dpsi F 4
  have r6 := e12_dpsi6 (x := x)
  have hp := e12_p_pos F
  nlinarith [mul_nonneg ha4.le hg, mul_pos (by linarith : (0 : ℝ) < oblX2 x 4 + oblX6 x 4 - 1) hp,
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - oblX6 x 4) (by linarith : (0 : ℝ) ≤
      ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 6 - x 1, x 2 - x 1⟫)]

/-- **`K0F34`: `4` below `3` along `x 2 - x 1`** from `g ≥ 0`, `m ≤ p`, `a4 ≤ a3`, `σ4 < σ3`, `c3 ≤ c4`. -/
theorem e12_43_of (F : S0xFac 9 s0x_S24 x) (hg : 0 ≤ ⟪x 0 - x 1, x 2 - x 1⟫)
    (hmp : ⟪x 6 - x 1, x 2 - x 1⟫ ≤ ⟪x 2 - x 1, x 2 - x 1⟫) (ha : oblX0 x 4 ≤ oblX0 x 3)
    (hs : oblX2 x 4 + oblX6 x 4 < oblX2 x 3 + oblX6 x 3) (hc : oblX6 x 3 ≤ oblX6 x 4) :
    ⟪x 4, x 2 - x 1⟫ < ⟪x 3, x 2 - x 1⟫ := by
  have r3 := e12_dpsi F 3
  have r4 := e12_dpsi F 4
  have hp := e12_p_pos F
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ oblX0 x 3 - oblX0 x 4) hg,
    mul_pos (by linarith : (0 : ℝ) < oblX2 x 3 + oblX6 x 3 - (oblX2 x 4 + oblX6 x 4)) hp,
    mul_nonneg (by linarith : (0 : ℝ) ≤ oblX6 x 4 - oblX6 x 3) (by linarith : (0 : ℝ) ≤
      ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 6 - x 1, x 2 - x 1⟫)]

/-- `CbarIn` gives `b3 + c3 > 1` (`omega3 > 0`, `a3 > 0`). -/
theorem cbar_b3c3 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) : 1 < oblX2 x 3 + oblX6 x 3 := by
  have ha3 : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (by decide)
  have h := hC.1
  simp only [omega3] at h
  have := (div_pos_iff_of_pos_right ha3).mp h
  linarith

/-! ### The residue -/

/-- What a residue point satisfies on `S3` with the `0 / 1` tie after `K0FARKAS`: `g < 0` or `p < m`, or an
`E12View` letter fails with its certificate's affine side condition: `0 < 5` (no certificate), `6 < 3` with
`c3 > 1`, `6 < 4` with `b4 + c4 ≤ 1` or `c4 > 1`, `4 < 3` with `a3 < a4`, `σ3 ≤ σ4` or `c4 < c3`. -/
def K0E12GRes (F : S0xFac 9 s0x_S24 x) : Prop :=
  F.f 3 (x 2) = F.f 3 (x 6) → ⟪x 0 - x 1, x 2 - x 6⟫ = 0 →
    (⟪x 0 - x 1, x 2 - x 1⟫ < 0 ∨ ⟪x 2 - x 1, x 2 - x 1⟫ < ⟪x 6 - x 1, x 2 - x 1⟫) ∨
      ⟪x 5, x 2 - x 1⟫ ≤ ⟪x 0, x 2 - x 1⟫ ∨
      (⟪F.N 8, x 2 - x 1⟫ ≤ 0 ∧ ⟪x 3, x 2 - x 1⟫ ≤ ⟪x 6, x 2 - x 1⟫ ∧ 1 < oblX6 x 3) ∨
      (0 < ⟪F.N 8, x 2 - x 1⟫ ∧
        ((⟪x 4, x 2 - x 1⟫ ≤ ⟪x 6, x 2 - x 1⟫ ∧ (oblX2 x 4 + oblX6 x 4 ≤ 1 ∨ 1 < oblX6 x 4)) ∨
          (⟪x 3, x 2 - x 1⟫ ≤ ⟪x 4, x 2 - x 1⟫ ∧ (oblX0 x 3 < oblX0 x 4 ∨
            oblX2 x 3 + oblX6 x 3 ≤ oblX2 x 4 + oblX6 x 4 ∨ oblX6 x 4 < oblX6 x 3))))

/-- **`K0S3TieRes` narrows to `K0E12GRes`** under `CbarIn` (`e12_63_of`, `e12_64_of`, `e12_43_of`). -/
theorem k0E12GRes_of (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hT : K0S3TieRes F) : K0E12GRes F := by
  intro hS3 h01
  rcases lt_or_ge ⟪x 0 - x 1, x 2 - x 1⟫ 0 with hg | hg
  · exact Or.inl (Or.inl hg)
  rcases lt_or_ge ⟪x 2 - x 1, x 2 - x 1⟫ ⟪x 6 - x 1, x 2 - x 1⟫ with hm | hm
  · exact Or.inl (Or.inr hm)
  right
  rcases hT hS3 h01 with h | ⟨h8, h36⟩ | ⟨h8, h⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h8, h36, ?_⟩)
    by_contra hc; push Not at hc
    exact absurd (e12_63_of F hg hm (cbar_b3c3 F hC) hc) (not_lt.2 h36)
  · refine Or.inr (Or.inr ⟨h8, ?_⟩)
    rcases h with h46 | h34
    · refine Or.inl ⟨h46, ?_⟩
      by_contra hc; push Not at hc
      exact absurd (e12_64_of F hg hm hc.1 hc.2) (not_lt.2 h46)
    · refine Or.inr ⟨h34, ?_⟩
      by_contra hc; push Not at hc
      exact absurd (e12_43_of F hg hm hc.1 hc.2.1 hc.2.2) (not_lt.2 h34)

/-- `Q45ResWR26` with the narrowed `E12View` failure on the tie. -/
def Q45ResWR28 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR26 F ∧ K0E12GRes F

/-- **`Q45ResWR26 ⊆ Q45ResWR28`** under `CbarIn`. -/
theorem q45ResWR28_of_R26 {F : S0xFac 9 s0x_S24 x} (hC : CbarIn x) (h : Q45ResWR26 F) : Q45ResWR28 F :=
  ⟨h, k0E12GRes_of F hC h.1.2⟩

/-- [OPEN] **The special piece after K0FARKAS, Rupert form**: `OpenSpecialR26` with `Q45ResWR28` in place of
`Q45ResWR26` (equivalent to it: `openSpecialR28_iff_R26`). -/
def OpenSpecialR28 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR28 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR28 ↔ OpenSpecialR26` (`q45ResWR28_of_R26` with `CbarIn` from `HoleFull`). -/
theorem openSpecialR28_iff_R26 : OpenSpecialR28 ↔ OpenSpecialR26 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR28_of_R26 hF.1.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR28 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R28 (h : OpenSpecialR28) : OpenSpecialQU :=
  openSpecialQU_of_R26 (openSpecialR28_iff_R26.1 h)

/-- [PROVED] Generic + special (after K0FARKAS) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R28 (h1 : OpenOB1) (h2 : OpenSpecialR28) : Open24Rupert :=
  open24Rupert_of_split_R26 h1 (openSpecialR28_iff_R26.1 h2)

end IK0E

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR28` (K0FARKAS). -/
theorem open24Rupert_of_cellCoverEmpty28_R28 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR28) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R26 hN (OSpec.openSpecialR28_iff_R26.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR28`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R28 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR28) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R26 hN (OSpec.openSpecialR28_iff_R26.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR28`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R28 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR28) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R26 hN (OSpec.openSpecialR28_iff_R26.1 hS)

end Minimality.T24.Cell
