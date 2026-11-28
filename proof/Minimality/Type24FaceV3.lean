module

public import Minimality.Type24FaceU
public import Minimality.Type24CorePieces12

/-!
# Type24FaceV3: the branch `b₃ > 1`, `φ₃(u) ≤ 0` of type 24 (FACEV3)

nopert229 notes/OB1-EXHAUST.md, section FACEV3.  On `b₃ > 1`, `φ₃(u) ≤ 0` the facet-only face of `A2.t7_32_62`
is empty (`φ₃ < 0` on `[u, E₁]`).  On the segment `[E₀, E₁] = [x₃ - x₂, x₆ - x₂]` the zero `v₃` of `φ₃` lies on
`[E₀, u]`, where `0536` owns the circle `236` (`φ₁ ≤ 0`).  So `cell0536.t7_32_62` (facets `-φ₁, φ₃, φ₄`) has
germs at `v₃` (falling towards `E₀`), at `E₀` (rising) and, when `φ₄(E₀) < 0`, at the zero `w₄` of `φ₄` (rising).
At `E₀` the circle `236` also enters `Cp` (`Cp.t7_32_36`, `R4b`, `φ₄(E₀) > 0`) and `P` (`P.t7_32_36`, `φ₄(E₀) ≤ 0`).

* `faceV3_N3_E1`, `faceV3_N1_v3`: the branch gives `φ₃(E₁) < 0` and `φ₁(v₃) ≤ 0`; `faceV3_N4_v3_of_E0`:
  `φ₄(E₀) ≥ 0` gives `φ₄(v₃) > 0` (for `φ₄(E₀) < 0` the sign of `φ₄(v₃)` is a hypothesis of the germs).
* `not_wallE_c0536t7_of_v3_le` (germ at `v₃`, `φ₁(v₃) ≤ 0` allowed), `not_wallE_c0536t7_of_w4` (germ at `w₄`),
  `not_wallE_P_t7_of_rim5OK_E0` (germ of `P.t7_32_36` at `E₀`, `b₃ > 1`, `φ₄(E₀) ≤ 0`).
* `faceV3_cover`: `¬ WallE` of `0536.t7_32_62`, `Cp.t7_32_36` or `P.t7_32_36`, or the residue `FaceV3Crown`
  (exhaustive by case split; ties land in the residue).  `faceV3Crown_of_allWallE`, `holeLeaf_faceV3Crown`, `_twin`.
* Back-port to the FaceU branch (`φ₃(u) > 0`): `not_wallE_c0536t7_of_w4_u` (generic form
  `not_wallE_c0536t7_of_w4_of_le`), `faceU_cover_W`, residue `FaceUCrownE0W`, `holeLeaf_faceUCrownE0W`, `_twin`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-! ## Facet letters on the branch -/

/-- On `b₃ > 1`, `φ₃(u) ≤ 0`: `φ₃(E₁) < 0` (from `a₃ u = E₀ + (b₃ - 1) E₁` and `φ₃(E₀) > 0`). -/
theorem faceV3_N3_E1 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) :
    ⟪F.N 3, x 6 - x 2⟫ < 0 := by
  have ha3 : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (by decide)
  have e := congrArg (fun w => ⟪F.N 3, w⟫) (a2u_smul F)
  simp only [real_inner_smul_right, inner_add_right] at e
  have h0 := a236_N3_E0 F
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg (sub_pos.2 hb3).le hc, mul_nonpos_of_nonneg_of_nonpos ha3.le hN3]

/-- `(φ₃(E₀) - φ₃(E₁)) ⟪n, v₃⟫ = φ₃(E₀) ⟪n, E₁⟫ - φ₃(E₁) ⟪n, E₀⟫`. -/
theorem faceV3_v3_mul (F : S0xFac 9 s0x_S24 x) (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0) (n : ℝ³) :
    (⟪F.N 3, x 3 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) * ⟪n, a2v3 x F⟫ =
      ⟪F.N 3, x 3 - x 2⟫ * ⟪n, x 6 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫ * ⟪n, x 3 - x 2⟫ := by
  have h0 := a236_N3_E0 F
  have hne : ⟪F.N 3, x 3 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫ ≠ 0 := by linarith
  rw [a2v3, inner_a236Seg, l3]
  field_simp
  ring

/-- `φ₁(E₀) = -(b₃ - 1) φ₁(E₁)`. -/
theorem faceV3_N1_E0 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 1, x 3 - x 2⟫ = -(oblX2 x 3 - 1) * ⟪F.N 1, x 6 - x 2⟫ := by
  have e3 := fac_eval F 1 3
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e3
  rw [← F.hN 1 (x 3) (x 2), ← F.hN 1 (x 6) (x 2), e3, F.zero 1 6 (by decide)]
  ring

/-- On `b₃ > 1`, `φ₃(u) ≤ 0`: `φ₁(v₃) ≤ 0` (`v₃` lies on `[E₀, u]`; `= 0` iff `φ₃(u) = 0`). -/
theorem faceV3_N1_v3 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) :
    ⟪F.N 1, a2v3 x F⟫ ≤ 0 := by
  have h3 := faceV3_N3_E1 F hb3 hN3
  have ha3 : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (by decide)
  have e := congrArg (fun w => ⟪F.N 3, w⟫) (a2u_smul F)
  simp only [real_inner_smul_right, inner_add_right] at e
  have hm := faceV3_v3_mul F h3 (F.N 1)
  rw [faceV3_N1_E0 F] at hm
  have h0 := a236_N3_E0 F
  have h1 := a236_N1_E1 F
  have hk : (⟪F.N 3, x 3 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) * ⟪F.N 1, a2v3 x F⟫ ≤ 0 := by
    rw [hm]
    have : ⟪F.N 3, x 3 - x 2⟫ * ⟪F.N 1, x 6 - x 2⟫ -
        ⟪F.N 3, x 6 - x 2⟫ * (-(oblX2 x 3 - 1) * ⟪F.N 1, x 6 - x 2⟫) =
        ⟪F.N 1, x 6 - x 2⟫ * (oblX0 x 3 * ⟪F.N 3, a2u x⟫) := by rw [e]; ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos h1.le (mul_nonpos_of_nonneg_of_nonpos ha3.le hN3)
  by_contra hc; push Not at hc
  nlinarith [mul_pos (by linarith : (0 : ℝ) < ⟪F.N 3, x 3 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) hc]

/-- `φ₄(E₀) ≥ 0` and `φ₃(E₁) < 0` give `φ₄(v₃) > 0` (`φ₄(E₁) > 0`). -/
theorem faceV3_N4_v3_of_E0 (F : S0xFac 9 s0x_S24 x) (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0)
    (h4 : 0 ≤ ⟪F.N 4, x 3 - x 2⟫) : 0 < ⟪F.N 4, a2v3 x F⟫ := by
  have hm := faceV3_v3_mul F h3 (F.N 4)
  have h0 := a236_N3_E0 F
  have h41 := a236_N4_E1 F
  by_contra hc; push Not at hc
  nlinarith [mul_pos h0 h41, mul_nonneg (neg_nonneg.2 h3.le) h4,
    mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ ⟪F.N 3, x 3 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) hc]

/-! ## The germs on the branch -/

/-- **FaceV3-0536 at `v₃` (ties allowed):** `b₃ > 1`, `φ₃(E₁) < 0`, `φ₁(v₃) ≤ 0`, `φ₄(v₃) > 0` and a crown-free
strict depth 4-cycle `(z₀, z₆, z₃, z₅)` at `v₃` certify `cell0536.t7_32_62` (germ falling towards `E₀`; when
`φ₁(v₃) = 0`, `-φ₁` rises to `E₀` by `b₃ > 1`).  Extends `not_wallE_c0536t7_of_v3` to `φ₁(v₃) = 0`. -/
theorem not_wallE_c0536t7_of_v3_le (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0) (hN1 : ⟪F.N 1, a2v3 x F⟫ ≤ 0) (hN4 : 0 < ⟪F.N 4, a2v3 x F⟫)
    (hdep : CpDepthOK ⟪x 0, a2v3 x F⟫ ⟪x 6, a2v3 x F⟫ ⟪x 3, a2v3 x F⟫ ⟪x 5, a2v3 x F⟫) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  obtain ⟨hl0, hl1⟩ := l3_mem F h3
  obtain ⟨i0, L, hr⟩ := rForm4_of_cpDepthOK (X := fun i => x (cell0536.r i)) (w := a2v3 x F) hdep
  intro hW
  refine hW.1 i0 L (segLet_of_germ_fall _ _ _ hl0 hl1.le fun i => ?_)
  change 0 < ⟪_, a2v3 x F⟫ ∨ (⟪_, a2v3 x F⟫ = 0 ∧ 0 < ⟪_, x 3 - x 2⟫)
  rcases i with t | j
  · fin_cases t
    · change 0 < ⟪-F.N 1, a2v3 x F⟫ ∨ (⟪-F.N 1, a2v3 x F⟫ = 0 ∧ 0 < ⟪-F.N 1, x 3 - x 2⟫)
      rw [inner_neg_left, inner_neg_left]
      rcases hN1.lt_or_eq with h | h
      · left; linarith
      · right; refine ⟨by rw [h]; simp, ?_⟩
        rw [← inner_neg_left]; exact neg_N1_E0_pos F hb3
    · right; exact ⟨a2v3_N3 F h3, a236_N3_E0 F⟩
    · left; exact hN4
  · left; exact hr j

/-- The zero of `φ₄` on `[E₀, E₁]` (used when `φ₄(E₀) < 0`). -/
noncomputable def faceV3L4 (F : S0xFac 9 s0x_S24 x) : ℝ :=
  ⟪F.N 4, x 3 - x 2⟫ / (⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 6 - x 2⟫)

/-- The point `w₄` where `φ₄` vanishes on `[E₀, E₁]`. -/
noncomputable def a2w4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : ℝ³ := a236Seg x (faceV3L4 F)

/-- **0536 at `w₄` (generic):** on `b₃ > 1`, when `φ₄(E₀) < 0` and some point `l` of the segment has `φ₄ > 0`,
`φ₁ ≤ 0`, `φ₃ ≥ 0`, a crown-free strict depth 4-cycle `(z₀, z₆, z₃, z₅)` at the zero `w₄` of `φ₄` certifies
`cell0536.t7_32_62` (germ rising: `φ₄(w₄) = 0`, and `w₄` lies strictly between `E₀` and `l`, so `φ₁(w₄) < 0`,
`φ₃(w₄) > 0`).  Instances: `l = v₃` (`not_wallE_c0536t7_of_w4`), `l = u` (`not_wallE_c0536t7_of_w4_u`). -/
theorem not_wallE_c0536t7_of_w4_of_le (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) {l : ℝ} (hl4 : 0 < ⟪F.N 4, a236Seg x l⟫)
    (hl1 : ⟪F.N 1, a236Seg x l⟫ ≤ 0) (hl3 : 0 ≤ ⟪F.N 3, a236Seg x l⟫)
    (hdep : CpDepthOK ⟪x 0, a2w4 x F⟫ ⟪x 6, a2w4 x F⟫ ⟪x 3, a2w4 x F⟫ ⟪x 5, a2w4 x F⟫) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  have h41 := a236_N4_E1 F
  have h30 := a236_N3_E0 F
  have h10 : ⟪F.N 1, x 3 - x 2⟫ < 0 := by
    have := neg_N1_E0_pos F hb3; rw [inner_neg_left] at this; linarith
  rw [inner_a236Seg] at hl4 hl1 hl3
  set m := faceV3L4 F with hm
  have hd : ⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 6 - x 2⟫ < 0 := by linarith
  have hm0 : 0 < m := div_pos_of_neg_of_neg h4 hd
  have hm1 : m < 1 := (div_lt_one_of_neg hd).2 (by linarith)
  have h4w : (1 - m) * ⟪F.N 4, x 3 - x 2⟫ + m * ⟪F.N 4, x 6 - x 2⟫ = 0 := by
    have hne : ⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 6 - x 2⟫ ≠ 0 := hd.ne
    rw [hm, faceV3L4]; field_simp; ring
  have hml : m < l := by nlinarith
  have hl0 : 0 < l := hm0.trans hml
  have e1 : l * ((1 - m) * ⟪F.N 1, x 3 - x 2⟫ + m * ⟪F.N 1, x 6 - x 2⟫) =
      (l - m) * ⟪F.N 1, x 3 - x 2⟫ + m * ((1 - l) * ⟪F.N 1, x 3 - x 2⟫ + l * ⟪F.N 1, x 6 - x 2⟫) := by ring
  have e3 : l * ((1 - m) * ⟪F.N 3, x 3 - x 2⟫ + m * ⟪F.N 3, x 6 - x 2⟫) =
      (l - m) * ⟪F.N 3, x 3 - x 2⟫ + m * ((1 - l) * ⟪F.N 3, x 3 - x 2⟫ + l * ⟪F.N 3, x 6 - x 2⟫) := by ring
  have h1w : (1 - m) * ⟪F.N 1, x 3 - x 2⟫ + m * ⟪F.N 1, x 6 - x 2⟫ < 0 := by
    have : l * ((1 - m) * ⟪F.N 1, x 3 - x 2⟫ + m * ⟪F.N 1, x 6 - x 2⟫) < 0 := by
      rw [e1]; nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hml) h10, mul_nonpos_of_nonneg_of_nonpos hm0.le hl1]
    by_contra hc; push Not at hc; nlinarith [mul_nonneg hl0.le hc]
  have h3w : 0 < (1 - m) * ⟪F.N 3, x 3 - x 2⟫ + m * ⟪F.N 3, x 6 - x 2⟫ := by
    have : 0 < l * ((1 - m) * ⟪F.N 3, x 3 - x 2⟫ + m * ⟪F.N 3, x 6 - x 2⟫) := by
      rw [e3]; nlinarith [mul_pos (sub_pos.2 hml) h30, mul_nonneg hm0.le hl3]
    by_contra hc; push Not at hc; nlinarith [mul_nonpos_of_nonneg_of_nonpos hl0.le hc]
  obtain ⟨i0, L, hr⟩ := rForm4_of_cpDepthOK (X := fun i => x (cell0536.r i)) (w := a2w4 x F) hdep
  intro hW
  refine hW.1 i0 L (segLet_of_germ_rise _ _ _ hm0.le hm1 fun i => ?_)
  change 0 < ⟪_, a236Seg x m⟫ ∨ (⟪_, a236Seg x m⟫ = 0 ∧ 0 < ⟪_, x 6 - x 2⟫)
  rcases i with t | j
  · fin_cases t
    · left; change 0 < ⟪-F.N 1, a236Seg x m⟫; rw [inner_neg_left, inner_a236Seg]; linarith
    · left; change 0 < ⟪F.N 3, a236Seg x m⟫; rw [inner_a236Seg]; exact h3w
    · right; change ⟪F.N 4, a236Seg x m⟫ = 0 ∧ 0 < ⟪F.N 4, x 6 - x 2⟫
      rw [inner_a236Seg]; exact ⟨h4w, h41⟩
  · left; exact hr j

/-- **FaceV3-0536 at `w₄`:** on `b₃ > 1`, `φ₃(u) ≤ 0`, when `φ₄(E₀) < 0 < φ₄(v₃)`, a crown-free strict depth
4-cycle `(z₀, z₆, z₃, z₅)` at `w₄` certifies `cell0536.t7_32_62` (germ rising towards `v₃`). -/
theorem not_wallE_c0536t7_of_w4 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) (h4v : 0 < ⟪F.N 4, a2v3 x F⟫)
    (hdep : CpDepthOK ⟪x 0, a2w4 x F⟫ ⟪x 6, a2w4 x F⟫ ⟪x 3, a2w4 x F⟫ ⟪x 5, a2w4 x F⟫) :
    ¬ WallE_cell0536_t7_32_62 x F :=
  have h3 := faceV3_N3_E1 F hb3 hN3
  not_wallE_c0536t7_of_w4_of_le F hb3 h4 h4v (faceV3_N1_v3 F hb3 hN3) (a2v3_N3 F h3).ge hdep

/-- **FaceU-0536 at `w₄` (back-port to the FaceU branch):** on `b₃ > 1`, `φ₃(u) > 0`, `φ₄(E₀) < 0` and a
crown-free strict depth 4-cycle `(z₀, z₆, z₃, z₅)` at `w₄` certify `cell0536.t7_32_62` (`φ₄(u) > 0`,
`φ₁(u) = 0`). -/
theorem not_wallE_c0536t7_of_w4_u (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hN3 : 0 < ⟪F.N 3, a2u x⟫) (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0)
    (hdep : CpDepthOK ⟪x 0, a2w4 x F⟫ ⟪x 6, a2w4 x F⟫ ⟪x 3, a2w4 x F⟫ ⟪x 5, a2w4 x F⟫) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  have hc : 0 < oblX0 x 3 / oblX2 x 3 :=
    div_pos ((M4.type24OfFac F).X0_pos (by decide)) (by linarith)
  have hp := a236Seg_lU F hb3
  refine not_wallE_c0536t7_of_w4_of_le F hb3 h4 (l := lU x) ?_ ?_ ?_ hdep
  · rw [hp, real_inner_smul_right]; exact mul_pos hc (a2u_N4 F hb3)
  · rw [hp, real_inner_smul_right, a2u_N1 F, mul_zero]
  · rw [hp, real_inner_smul_right]; exact (mul_pos hc hN3).le

/-- **FaceV3-P at `E₀` (`P.t7_32_36` germ at `E₀ = x₃ - x₂` towards `x₃ - x₆`):** on `b₃ > 1` (so `-φ₁(E₀) > 0`),
`φ₄(E₀) ≤ 0` and `Rim5OK` on `(z₀, z₄, z₆, z₂, z₅)` at `E₀` certify `P.t7_32_36` (`-φ₀, -φ₂ > 0` at `E₀` always;
`-φ₄` rises to `x₃ - x₆` when it vanishes at `E₀`).  The `b₃ ≤ 1` lemmas of `Type24CorePieces12` never see `E₀`. -/
theorem not_wallE_P_t7_of_rim5OK_E0 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h4 : ⟪F.N 4, x 3 - x 2⟫ ≤ 0)
    (hrim : Rim5OK ⟪x 0, x 3 - x 2⟫ ⟪x 4, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫ ⟪x 2, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫) :
    ¬ WallE_cellP_t7_32_36 x F := by
  set W := wall_cellP_t7_32_36 F
  have hE0 := pt7_E0_facet_signs F
  have hE1 := pt7_E1_facet_signs F
  have hfac : GermAtE0 W.fac W.E0 W.E1 := by
    intro i; fin_cases i
    · exact Or.inl hE0.1
    · exact Or.inl (hE0.2.2.1.mpr hb3)
    · exact Or.inl hE0.2.1
    · change 0 < ⟪-F.N 4, x 3 - x 2⟫ ∨ (⟪-F.N 4, x 3 - x 2⟫ = 0 ∧ 0 < ⟪-F.N 4, x 3 - x 6⟫)
      rcases h4.lt_or_eq with h | h
      · left; rw [inner_neg_left]; linarith
      · right; exact ⟨by rw [inner_neg_left, h, neg_zero], hE1.2.1⟩
  have hrim' : Rim5OK ⟪x (cellP.r 0), W.E0⟫ ⟪x (cellP.r 1), W.E0⟫ ⟪x (cellP.r 2), W.E0⟫
      ⟪x (cellP.r 3), W.E0⟫ ⟪x (cellP.r 4), W.E0⟫ := hrim
  obtain ⟨i0, L, hr⟩ := rForm5_of_rim5OK (X := fun i => x (cellP.r i)) hrim'
  exact not_wallE_of_germ_E0 F cellP W _ hfac (Or.inl ⟨i0, L, fun j => Or.inl (hr j)⟩)

/-! ## The FaceV3 cover and the hole -/

/-- **The FaceV3 residue:** none of the five germs applies: not (`φ₄(v₃) > 0` and `(z₀, z₆, z₃, z₅)` strict
crown-free at `v₃`), not the `0536` germ at `E₀`, not `R4b` (`Cp.t7` at `E₀`), not the `P.t7` germ at `E₀`, not the
`0536` germ at `w₄`. -/
def FaceV3Crown (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ¬ (0 < ⟪F.N 4, a2v3 x F⟫ ∧
      CpDepthOK ⟪x 0, a2v3 x F⟫ ⟪x 6, a2v3 x F⟫ ⟪x 3, a2v3 x F⟫ ⟪x 5, a2v3 x F⟫) ∧
  ¬ (0 ≤ ⟪F.N 4, x 3 - x 2⟫ ∧
      CpDepthOK ⟪x 0, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫ ⟪x 3, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫) ∧
  ¬ (0 < ⟪F.N 4, x 3 - x 2⟫ ∧
      CpDepthOK ⟪x 0, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫ ⟪x 2, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫) ∧
  ¬ (⟪F.N 4, x 3 - x 2⟫ ≤ 0 ∧
      Rim5OK ⟪x 0, x 3 - x 2⟫ ⟪x 4, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫ ⟪x 2, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫) ∧
  ¬ (⟪F.N 4, x 3 - x 2⟫ < 0 ∧ 0 < ⟪F.N 4, a2v3 x F⟫ ∧
      CpDepthOK ⟪x 0, a2w4 x F⟫ ⟪x 6, a2w4 x F⟫ ⟪x 3, a2w4 x F⟫ ⟪x 5, a2w4 x F⟫)

/-- **FaceV3 cover (exhaustive by case split):** on `b₃ > 1`, `φ₃(u) ≤ 0`: `¬ WallE` of `cell0536.t7_32_62`
(germ at `v₃`, `E₀` or `w₄`), or of the core wall `Cp.t7_32_36` (`R4b`), or of `P.t7_32_36` (germ at `E₀`), or the
residue `FaceV3Crown`. -/
theorem faceV3_cover (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) :
    ¬ WallE_cell0536_t7_32_62 x F ∨ ¬ WallE_cellCp_t7_32_36 x F ∨ ¬ WallE_cellP_t7_32_36 x F ∨
      FaceV3Crown x F := by
  have h3 := faceV3_N3_E1 F hb3 hN3
  by_cases hv : 0 < ⟪F.N 4, a2v3 x F⟫ ∧
      CpDepthOK ⟪x 0, a2v3 x F⟫ ⟪x 6, a2v3 x F⟫ ⟪x 3, a2v3 x F⟫ ⟪x 5, a2v3 x F⟫
  · exact Or.inl (not_wallE_c0536t7_of_v3_le F hb3 h3 (faceV3_N1_v3 F hb3 hN3) hv.1 hv.2)
  by_cases hE : 0 ≤ ⟪F.N 4, x 3 - x 2⟫ ∧
      CpDepthOK ⟪x 0, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫ ⟪x 3, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫
  · exact Or.inl (not_wallE_c0536t7_of_E0 F hb3 hE.1 hE.2)
  by_cases hR : 0 < ⟪F.N 4, x 3 - x 2⟫ ∧
      CpDepthOK ⟪x 0, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫ ⟪x 2, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫
  · exact Or.inr (Or.inl (not_wallE_Cp_t7_of_R4b_E0 F hb3 (pt7_E0_facet_signs F).2.1 hR.1 hR.2))
  by_cases hP : ⟪F.N 4, x 3 - x 2⟫ ≤ 0 ∧
      Rim5OK ⟪x 0, x 3 - x 2⟫ ⟪x 4, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫ ⟪x 2, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫
  · exact Or.inr (Or.inr (Or.inl (not_wallE_P_t7_of_rim5OK_E0 F hb3 hP.1 hP.2)))
  by_cases hw : ⟪F.N 4, x 3 - x 2⟫ < 0 ∧ 0 < ⟪F.N 4, a2v3 x F⟫ ∧
      CpDepthOK ⟪x 0, a2w4 x F⟫ ⟪x 6, a2w4 x F⟫ ⟪x 3, a2w4 x F⟫ ⟪x 5, a2w4 x F⟫
  · exact Or.inl (not_wallE_c0536t7_of_w4 F hb3 hN3 hw.1 hw.2.1 hw.2.2)
  exact Or.inr (Or.inr (Or.inr ⟨hv, hE, hR, hP, hw⟩))

/-- Projection of the core wall `Cp.t7_32_36` from `AllWallE`. -/
theorem wallE_Cpt7_of_allWallE {F : S0xFac 9 s0x_S24 x} (h : AllWallE x F) : WallE_cellCp_t7_32_36 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Projection of `P.t7_32_36` from `AllWallE`. -/
theorem wallE_Pt7_of_allWallE {F : S0xFac 9 s0x_S24 x} (h : AllWallE x F) : WallE_cellP_t7_32_36 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **FaceV3 with all walls empty:** `AllWallE` on the branch `b₃ > 1`, `φ₃(u) ≤ 0` forces `FaceV3Crown`
(generic in `(x, F)`, so it applies to the `π_24` twin as well). -/
theorem faceV3Crown_of_allWallE (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0)
    (hW : AllWallE x F) : FaceV3Crown x F := by
  rcases faceV3_cover F hb3 hN3 with h | h | h | h
  · exact absurd (wallE_c0536t7_of_allWallE hW) h
  · exact absurd (wallE_Cpt7_of_allWallE hW) h
  · exact absurd (wallE_Pt7_of_allWallE hW) h
  · exact h

/-- **FaceV3 on the hole:** a hole point on the branch `b₃ > 1`, `φ₃(u) ≤ 0` of `(x, F)` is in `FaceV3Crown x F`
(no `OB1` or `CbarIn` hypothesis needed). -/
theorem holeLeaf_faceV3Crown {F : S0xFac 9 s0x_S24 x} (hF : HoleLeaf x F)
    (hb3 : 1 < oblX2 x 3) (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) : FaceV3Crown x F :=
  faceV3Crown_of_allWallE F hb3 hN3 ((allWallE2S_iff x F).1 (holeLeaf_allWallE2S hF)).1.1

/-- **FaceV3 on the hole, twin side:** the same on the `π_24` twin `(x ∘ π_24, sym24 F)`. -/
theorem holeLeaf_faceV3Crown_twin {F : S0xFac 9 s0x_S24 x} (hF : HoleLeaf x F)
    (hb3 : 1 < oblX2 (x ∘ Sym.pi24) 3) (hN3 : ⟪(Sym.sym24 F).N 3, a2u (x ∘ Sym.pi24)⟫ ≤ 0) :
    FaceV3Crown (x ∘ Sym.pi24) (Sym.sym24 F) :=
  faceV3Crown_of_allWallE (Sym.sym24 F) hb3 hN3 ((allWallE2S_iff x F).1 (holeLeaf_allWallE2S hF)).2.1

/-! ## Back-port to the FaceU branch (`b₃ > 1`, `φ₃(u) > 0`)

On the FaceU residue `FaceUCrownE0` (915 sides) `φ₄(E₀) ≤ 0` holds on every sampled side, so the two germs of this
file that live at `E₀` / `w₄` apply there as well: `P.t7_32_36` at `E₀` and `0536` at `w₄`. -/

/-- **The FaceU residue after the `P.t7` germ at `E₀` and the `0536` germ at `w₄`.** -/
def FaceUCrownE0W (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  FaceUCrownE0 x F ∧
  ¬ (⟪F.N 4, x 3 - x 2⟫ < 0 ∧
      CpDepthOK ⟪x 0, a2w4 x F⟫ ⟪x 6, a2w4 x F⟫ ⟪x 3, a2w4 x F⟫ ⟪x 5, a2w4 x F⟫) ∧
  ¬ (⟪F.N 4, x 3 - x 2⟫ ≤ 0 ∧
      Rim5OK ⟪x 0, x 3 - x 2⟫ ⟪x 4, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫ ⟪x 2, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫)

/-- **FaceU cover with the `E₀` / `w₄` germs:** on `b₃ > 1`, `φ₃(u) > 0`: `¬ A236E`, or `¬ WallE` of
`0536.t7_32_62`, `Cp.t7_32_36` or `P.t7_32_36`, or the residue `FaceUCrownE0W`. -/
theorem faceU_cover_W (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : 0 < ⟪F.N 3, a2u x⟫) :
    ¬ A236E x F ∨ ¬ WallE_cell0536_t7_32_62 x F ∨ ¬ WallE_cellCp_t7_32_36 x F ∨
      ¬ WallE_cellP_t7_32_36 x F ∨ FaceUCrownE0W x F := by
  rcases faceU_cover_E0 F hb3 hN3 with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  by_cases hw : ⟪F.N 4, x 3 - x 2⟫ < 0 ∧
      CpDepthOK ⟪x 0, a2w4 x F⟫ ⟪x 6, a2w4 x F⟫ ⟪x 3, a2w4 x F⟫ ⟪x 5, a2w4 x F⟫
  · exact Or.inr (Or.inl (not_wallE_c0536t7_of_w4_u F hb3 hN3 hw.1 hw.2))
  by_cases hP : ⟪F.N 4, x 3 - x 2⟫ ≤ 0 ∧
      Rim5OK ⟪x 0, x 3 - x 2⟫ ⟪x 4, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫ ⟪x 2, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫
  · exact Or.inr (Or.inr (Or.inr (Or.inl (not_wallE_P_t7_of_rim5OK_E0 F hb3 hP.1 hP.2))))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hw, hP⟩)))

/-- `A236E` and `AllWallE` on the FaceU branch force `FaceUCrownE0W` (generic, so also for the twin). -/
theorem faceUCrownE0W_of_allWallE (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : 0 < ⟪F.N 3, a2u x⟫)
    (hA : A236E x F) (hW : AllWallE x F) : FaceUCrownE0W x F := by
  rcases faceU_cover_W F hb3 hN3 with h | h | h | h | h
  · exact absurd hA h
  · exact absurd (wallE_c0536t7_of_allWallE hW) h
  · exact absurd (wallE_Cpt7_of_allWallE hW) h
  · exact absurd (wallE_Pt7_of_allWallE hW) h
  · exact h

/-- **FaceU on the hole, sharpened:** a hole point (`OB1`) on the branch `b₃ > 1`, `φ₃(u) > 0` is in
`FaceUCrownE0W`. -/
theorem holeLeaf_faceUCrownE0W {F : S0xFac 9 s0x_S24 x} (hF : HoleLeaf x F) (hO : H24K.SAT.OB1 x)
    (hb3 : 1 < oblX2 x 3) (hN3 : 0 < ⟪F.N 3, a2u x⟫) : FaceUCrownE0W x F :=
  faceUCrownE0W_of_allWallE F hb3 hN3 (holeLeaf_a236E hF hO)
    ((allWallE2S_iff x F).1 (holeLeaf_allWallE2S hF)).1.1

/-- **FaceU on the hole, sharpened, twin side.** -/
theorem holeLeaf_faceUCrownE0W_twin {F : S0xFac 9 s0x_S24 x} (hF : HoleLeaf x F) (hO : H24K.SAT.OB1 x)
    (hb3 : 1 < oblX2 (x ∘ Sym.pi24) 3) (hN3 : 0 < ⟪(Sym.sym24 F).N 3, a2u (x ∘ Sym.pi24)⟫) :
    FaceUCrownE0W (x ∘ Sym.pi24) (Sym.sym24 F) :=
  faceUCrownE0W_of_allWallE (Sym.sym24 F) hb3 hN3 (holeLeaf_a236E_twin hF hO)
    ((allWallE2S_iff x F).1 (holeLeaf_allWallE2S hF)).2.1

end Minimality.T24.Cell
