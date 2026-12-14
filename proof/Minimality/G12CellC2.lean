module

public import Minimality.G12CellC

@[expose] public section

set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# G12CellC2: shrinking `G12CellCRem` (Carbon A399; hand claims checked, scratch)

* `fact8_of_le1`, `tT8_pos_of_lt1`: for `r <= 1` the N3 condition is automatic, and for `r < 1` facet 8 flips.
* `u70_rupert_lt1`, `u70n_rupert_lt1`: the `r < 1` fallback closer (rim `0-4-6-3-2`, both orientations).
* `n3W_pos_of_v012`: `A N3.W = N3.V012 - (B - o3 A) N3.E1`.
* `sx_identity`: `B (-Sx) = -o3 H3_num + (B - o3 A) (-K)`, `K = <x3 - x2, E0>`; `sx_neg_of_K`.
* `CellCCondsB`, `rupert_of_condsB`, `G12CellCRem2`, `cellCRem_of_rem2`, and the scalar sufficient condition
  `condsB_of_scalars`.
-/

namespace Minimality.G12CellC2

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.ViewCell
  Minimality.G12Units Minimality.G13TieProof Minimality.G13TieCProof Minimality.ViewP
  Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close Minimality.T24
  Minimality.CoverOB1 Minimality.ChainAssembly Minimality.G13Assembly2 Minimality.H24K.SAT Minimality.Frame Minimality.RimCell
  Minimality.G12CellC Minimality.ChainTails3

variable {x : Fin 7 → ℝ³}

/-! ### 1. `r <= 1` -/

theorem fact8_of_le1 (F : S0xFac 9 s0x_S24 x) (h : Yf x 3 2 ≤ 1) :
    (Yf x 3 2 - 1) * (-F.f 3 (x 2)) < Yf x 3 2 * (-F.f 3 (x 6)) := by
  have hr := x6_pos' F 3 (by simp)
  have h2 : 0 < -F.f 3 (x 2) := neg_pos.mpr (F.neg 3 2 (by decide))
  have h6 : 0 < -F.f 3 (x 6) := neg_pos.mpr (F.neg 3 6 (by decide))
  nlinarith [mul_nonneg (sub_nonneg.2 h) h2.le, mul_pos hr h6]

theorem tT8_pos_of_lt1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (h7 : Yf x 3 2 < 1) :
    0 < ⟪F.N 8, wvec x⟫ := by
  have e := tT8 F hch
  have hf := F.neg 8 2 (by decide)
  have h2 : 0 < Yf x 3 0 * ⟪F.N 8, wvec x⟫ := by
    rw [e]; exact mul_pos_of_neg_of_neg (by linarith) hf
  by_contra h; push Not at h
  nlinarith [mul_nonneg hch.cham.pa3.le (neg_nonneg.2 h)]

/-- **U70 with facet 8 flipped** (`r < 1`): rim `0-4-6-3-2`; extra clause `z4 < z6 or z3 < z6`. -/
theorem u70_rupert_lt1 (F : S0xFac 9 s0x_S24 x)
    (h1 : 0 < ⟪F.N 1, cross (F.N 7) (F.N 0)⟫) (h2 : ⟪F.N 2, cross (F.N 7) (F.N 0)⟫ < 0)
    (h3 : ⟪F.N 3, cross (F.N 7) (F.N 0)⟫ < 0) (h4 : 0 < ⟪F.N 4, cross (F.N 7) (F.N 0)⟫)
    (h5 : 0 < ⟪F.N 5, cross (F.N 7) (F.N 0)⟫) (h6 : ⟪F.N 6, cross (F.N 7) (F.N 0)⟫ < 0)
    (h8 : ⟪F.N 8, cross (F.N 7) (F.N 0)⟫ < 0)
    (r02 : ⟪x 0, cross (F.N 7) (F.N 0)⟫ < ⟪x 2, cross (F.N 7) (F.N 0)⟫)
    (r23 : ⟪x 2, cross (F.N 7) (F.N 0)⟫ < ⟪x 3, cross (F.N 7) (F.N 0)⟫)
    (hz : ⟪x 4, cross (F.N 7) (F.N 0)⟫ < ⟪x 6, cross (F.N 7) (F.N 0)⟫ ∨
      ⟪x 3, cross (F.N 7) (F.N 0)⟫ < ⟪x 6, cross (F.N 7) (F.N 0)⟫) :
    IsRupert (Finset.univ.image x) := by
  have g70 := unit_n_a_zero F 7 0
  have g00 := unit_n_b_zero F 7 0
  have g71 := unit_na_v1 F 7 0
  have g01 := unit_nb_v1 F 7 0 1 h1.ne'
  refine Minimality.T24.RCell.lexAny_isRupert F ?_
  exact lexAny_of_cells F ![Lev.free, Lev.free, Lev.nrm 7 true] (unitFr F 7 0)
    [[[(7, 0, .zero)]], [[(7, 1, .zero)]], [[(0, 0, .zero)]], [[(0, 1, .pos)]], [[(1, 0, .pos)]],
      [[(2, 0, .neg)]], [[(3, 0, .neg)]], [[(4, 0, .pos)]], [[(5, 0, .pos)]], [[(6, 0, .neg)]],
      [[(8, 0, .neg)]]]
    ⟨g70, g71, g00, g01, h1, h2, h3, h4, h5, h6, h8⟩
    [[(0, 2, 0, .neg)], [(2, 3, 0, .neg)], [(4, 6, 0, .neg), (3, 6, 0, .neg)]] ⟨r02, r23, hz⟩ [] trivial [] trivial (by decide)

/-- The reversed orientation of `u70_rupert_lt1`. -/
theorem u70n_rupert_lt1 (F : S0xFac 9 s0x_S24 x)
    (h1 : ⟪F.N 1, cross (F.N 7) (F.N 0)⟫ < 0) (h2 : 0 < ⟪F.N 2, cross (F.N 7) (F.N 0)⟫)
    (h3 : 0 < ⟪F.N 3, cross (F.N 7) (F.N 0)⟫) (h4 : ⟪F.N 4, cross (F.N 7) (F.N 0)⟫ < 0)
    (h5 : ⟪F.N 5, cross (F.N 7) (F.N 0)⟫ < 0) (h6 : 0 < ⟪F.N 6, cross (F.N 7) (F.N 0)⟫)
    (h8 : 0 < ⟪F.N 8, cross (F.N 7) (F.N 0)⟫)
    (r02 : ⟪x 2, cross (F.N 7) (F.N 0)⟫ < ⟪x 0, cross (F.N 7) (F.N 0)⟫)
    (r23 : ⟪x 3, cross (F.N 7) (F.N 0)⟫ < ⟪x 2, cross (F.N 7) (F.N 0)⟫)
    (hz : ⟪x 6, cross (F.N 7) (F.N 0)⟫ < ⟪x 4, cross (F.N 7) (F.N 0)⟫ ∨
      ⟪x 6, cross (F.N 7) (F.N 0)⟫ < ⟪x 3, cross (F.N 7) (F.N 0)⟫) :
    IsRupert (Finset.univ.image x) := by
  have g70 := unit_n_a_zero F 7 0
  have g00 := unit_n_b_zero F 7 0
  have g71 : ⟪F.N 7, -unitV1 F 7 0⟫ = 0 := by rw [inner_neg_right, unit_na_v1, neg_zero]
  have g01 : ⟪F.N 0, -unitV1 F 7 0⟫ < 0 := by
    have := unit_nb_v1 F 7 0 1 h1.ne
    rw [inner_neg_right]; linarith
  refine Minimality.T24.RCell.lexAny_isRupert F ?_
  exact lexAny_of_cells F u70nL (unitFrN F 7 0)
    [[[(7, 0, .zero)]], [[(7, 1, .zero)]], [[(0, 0, .zero)]], [[(0, 1, .neg)]], [[(1, 0, .neg)]],
      [[(2, 0, .pos)]], [[(3, 0, .pos)]], [[(4, 0, .neg)]], [[(5, 0, .neg)]], [[(6, 0, .pos)]],
      [[(8, 0, .pos)]]]
    ⟨g70, g71, g00, g01, h1, h2, h3, h4, h5, h6, h8⟩
    [[(0, 2, 0, .pos)], [(2, 3, 0, .pos)], [(4, 6, 0, .pos), (3, 6, 0, .pos)]] ⟨r02, r23, hz⟩ [] trivial [] trivial (by decide)

/-! ### 2. Fact 8 for `r > 1` -/

theorem n3W_pos_of_v012 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (hC : CbarIn x) (hL2 : BoxL2 x F) (hV : 0 < ⟪F.N 3, V012 x⟫)
    (hE : ⟪F.N 3, x 2 - x 1⟫ ≤ 0) : 0 < ⟪F.N 3, wvec x⟫ := by
  have hB := (boxL2_iff_omega3 F hO hC).1 hL2
  obtain ⟨hA, -, -, -⟩ := v012_pos_of_ob1 F hO
  have e : (Gm x 1 1 - Gm x 0 1) * ⟪F.N 3, wvec x⟫ =
      ⟪F.N 3, V012 x⟫ - ((Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1)) * ⟪F.N 3, x 2 - x 1⟫ := by
    rw [V012_eq x]; simp only [wvec, inner_add_right, real_inner_smul_right]; ring
  have : 0 < (Gm x 1 1 - Gm x 0 1) * ⟪F.N 3, wvec x⟫ := by
    rw [e]; nlinarith [mul_nonneg (sub_pos.2 hB).le (neg_nonneg.2 hE)]
  exact pos_of_mul_pos_right this hA.le

/-! ### 3. The `Sx` identity -/

/-- `K = <x3 - x2, E0>`. -/
noncomputable def Kx (x : Fin 7 → ℝ³) : ℝ :=
  Yf x 3 0 * Gm x 0 0 + (Yf x 3 1 - 1) * Gm x 0 1 + Yf x 3 2 * Gm x 0 2

theorem sx_identity (x : Fin 7 → ℝ³) :
    (Gm x 0 0 - Gm x 0 1) * (-Sx x) = -omega3 x * H3_num x -
      ((Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1)) * Kx x := by
  simp only [Sx, H3_num, M22_012_eq, Kx]; ring

theorem sx_neg_of_K (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) (hL2 : BoxL2 x F)
    (ho3 : 0 < omega3 x) (hH : H3_num x ≤ 0) (hK : Kx x ≤ 0) (hs : H3_num x < 0 ∨ Kx x < 0) : Sx x < 0 := by
  have hB := (boxL2_iff_omega3 F hO hC).1 hL2
  obtain ⟨-, hBp, -, -⟩ := v012_pos_of_ob1 F hO
  have e := sx_identity x
  have hpos : 0 < (Gm x 0 0 - Gm x 0 1) * (-Sx x) := by
    rw [e]
    rcases hs with h | h
    · nlinarith [mul_pos ho3 (neg_pos.2 h), mul_nonneg (sub_pos.2 hB).le (neg_nonneg.2 hK)]
    · nlinarith [mul_nonneg ho3.le (neg_nonneg.2 hH), mul_pos (sub_pos.2 hB) (neg_pos.2 h)]
  have := pos_of_mul_pos_right hpos hBp.le
  linarith

/-! ### 4. Weaker conditions and the reduction -/

/-- Cell C conditions, second form: either `r > 1` with `N3.W > 0`, or `r < 1` with the z-clause; and `Sx < 0`. -/
def CellCCondsB (y : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 y) : Prop :=
  Sx y < 0 ∧ ((1 < Yf y 3 2 ∧ 0 < ⟪F.N 3, wvec y⟫) ∨
    (Yf y 3 2 < 1 ∧ (⟪y 6, wvec y⟫ < ⟪y 4, wvec y⟫ ∨ ⟪y 6, wvec y⟫ < ⟪y 3, wvec y⟫)))


theorem rupert_of_condsB (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (hC : CbarIn x) (hL2 : BoxL2 x F) (hc : CellCCondsB x F) : IsRupert (Finset.univ.image x) := by
  obtain ⟨h9, hcase⟩ := hc
  have hB := (boxL2_iff_omega3 F hO hC).1 hL2
  obtain ⟨c, hc0, hu⟩ := u0_eq F hch
  have hS := inner_x3_x2 F
  have h9' : ⟪x 3, wvec x⟫ - ⟪x 2, wvec x⟫ < 0 := h9.trans_eq' hS.symm
  rcases lt_or_gt_of_ne hc0 with hc | hc
  · obtain ⟨f1, f5, f2, f4, f6, r02⟩ := u70_facts16_neg F hch hB hc hu
    have r23 : ⟪x 2, cross (F.N 7) (F.N 0)⟫ < ⟪x 3, cross (F.N 7) (F.N 0)⟫ := by
      rw [hu, real_inner_smul_right, real_inner_smul_right]; nlinarith [mul_pos_of_neg_of_neg hc h9']
    rcases hcase with ⟨h7, h8⟩ | ⟨h7, hz⟩
    · refine u70_rupert_of (F := F) ⟨f1, f2, ?_, f4, f5, f6, ?_, r02, r23⟩
      · rw [hu, real_inner_smul_right]; exact mul_neg_of_neg_of_pos hc h8
      · rw [hu, real_inner_smul_right]; exact mul_pos_of_neg_of_neg hc (tT8_neg F hch h7)
    · refine u70_rupert_lt1 F f1 f2 ?_ f4 f5 f6 ?_ r02 r23 ?_
      · rw [hu, real_inner_smul_right]
        exact mul_neg_of_neg_of_pos hc (tT3_pos F hch (fact8_of_le1 F h7.le))
      · rw [hu, real_inner_smul_right]; exact mul_neg_of_neg_of_pos hc (tT8_pos_of_lt1 F hch h7)
      · rw [hu, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
        rcases hz with h | h
        · exact Or.inl (mul_lt_mul_of_neg_left h hc)
        · exact Or.inr (mul_lt_mul_of_neg_left h hc)
  · obtain ⟨f1, f5, f2, f4, f6, r02⟩ := u70_facts16_pos F hch hB hc hu
    have r23 : ⟪x 3, cross (F.N 7) (F.N 0)⟫ < ⟪x 2, cross (F.N 7) (F.N 0)⟫ := by
      rw [hu, real_inner_smul_right, real_inner_smul_right]; nlinarith [mul_neg_of_pos_of_neg hc h9']
    rcases hcase with ⟨h7, h8⟩ | ⟨h7, hz⟩
    · refine u70n_rupert_of (F := F) ⟨f1, f2, ?_, f4, f5, f6, ?_, r02, r23⟩
      · rw [hu, real_inner_smul_right]; exact mul_pos hc h8
      · rw [hu, real_inner_smul_right]; exact mul_neg_of_pos_of_neg hc (tT8_neg F hch h7)
    · refine u70n_rupert_lt1 F f1 f2 ?_ f4 f5 f6 ?_ r02 r23 ?_
      · rw [hu, real_inner_smul_right]; exact mul_pos hc (tT3_pos F hch (fact8_of_le1 F h7.le))
      · rw [hu, real_inner_smul_right]; exact mul_pos hc (tT8_pos_of_lt1 F hch h7)
      · rw [hu, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
        rcases hz with h | h
        · exact Or.inl (mul_lt_mul_of_pos_left h hc)
        · exact Or.inr (mul_lt_mul_of_pos_left h hc)

theorem condsB_of_scalars (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (hC : CbarIn x) (hL2 : BoxL2 x F) (hH : H3_num x ≤ 0) (hK : Kx x ≤ 0)
    (hs : H3_num x < 0 ∨ Kx x < 0)
    (h : (1 < Yf x 3 2 ∧ 0 < ⟪F.N 3, V012 x⟫ ∧ ⟪F.N 3, x 2 - x 1⟫ ≤ 0) ∨
      (Yf x 3 2 < 1 ∧ (⟪x 6, wvec x⟫ < ⟪x 4, wvec x⟫ ∨ ⟪x 6, wvec x⟫ < ⟪x 3, wvec x⟫))) :
    CellCCondsB x F := by
  refine ⟨sx_neg_of_K F hO hC hL2 hch.cham.po3 hH hK hs, ?_⟩
  rcases h with ⟨h7, hV, hE⟩ | h
  · exact Or.inl ⟨h7, n3W_pos_of_v012 F hO hC hL2 hV hE⟩
  · exact Or.inr h

open Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.G13Corner7Proof Minimality.ChainTails3 Minimality.T24.Sym in
/-- **`G12CellCRem2`**: the shrunk remainder (hypothesis `not CellCCondsB` instead of `not CellCConds`). -/
def G12CellCRem2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → omega3 x ≤ 1 → H3_num (x ∘ pi24) ≤ 0 →
    ¬ CellCCondsB (x ∘ pi24) (sym24 F) → IsRupert (univ.image x)

open Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.G13Corner7Proof Minimality.ChainTails3 Minimality.T24.Sym in
theorem cellCRem_of_rem2 (h : G12CellCRem2) : G12CellCRem := by
  intro x F s τ hG h1 h2 ho hH _
  by_cases hc : CellCCondsB (x ∘ pi24) (sym24 F)
  · by_contra hR
    have hCR' := coreRest_mirror hG.1 hR
    exact hR (isRupert_of_comp_pi24 (rupert_of_condsB (sym24 F) (chamber24_of_hole hCR') hCR'.1
      hCR'.2.1.1.1 hG.2.2.2 hc))
  · exact h x F s τ hG h1 h2 ho hH hc

/-- The scalar conditions at the mirror (all `<=` / strict signs of explicit quantities). -/
def CellCScalars (y : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 y) : Prop :=
  Kx y ≤ 0 ∧ (H3_num y < 0 ∨ Kx y < 0) ∧
    ((1 < Yf y 3 2 ∧ 0 < ⟪F.N 3, V012 y⟫ ∧ ⟪F.N 3, y 2 - y 1⟫ ≤ 0) ∨
      (Yf y 3 2 < 1 ∧ (⟪y 6, wvec y⟫ < ⟪y 4, wvec y⟫ ∨ ⟪y 6, wvec y⟫ < ⟪y 3, wvec y⟫)))

open Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.G13Corner7Proof Minimality.ChainTails3 Minimality.T24.Sym in
/-- **`G12CellCRem3`**: remainder with the scalar conditions failing at the mirror. -/
def G12CellCRem3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → omega3 x ≤ 1 → H3_num (x ∘ pi24) ≤ 0 →
    ¬ CellCScalars (x ∘ pi24) (sym24 F) → IsRupert (univ.image x)

open Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.G13Corner7Proof Minimality.ChainTails3 Minimality.T24.Sym in
theorem cellCRem2_of_rem3 (h : G12CellCRem3) : G12CellCRem2 := by
  intro x F s τ hG h1 h2 ho hH _
  by_cases hc : CellCScalars (x ∘ pi24) (sym24 F)
  · by_contra hR
    have hCR' := coreRest_mirror hG.1 hR
    obtain ⟨hK, hs, hcase⟩ := hc
    exact hR (isRupert_of_comp_pi24 (rupert_of_condsB (sym24 F) (chamber24_of_hole hCR') hCR'.1
      hCR'.2.1.1.1 hG.2.2.2 (condsB_of_scalars (sym24 F) (chamber24_of_hole hCR') hCR'.1
        hCR'.2.1.1.1 hG.2.2.2 hH hK hs hcase)))
  · exact h x F s τ hG h1 h2 ho hH hc

/-- The honest scalar form: `Sx < 0` (not `K <= 0`: `K <= 0` holds on only 290 of the 961 sampled cell-C points)
plus the N3 route (`r > 1`, `N3.V012 > 0`, `N3.E1 <= 0`: 961 of 961) or the `r < 1` route. -/
def CellCScalarsS (y : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 y) : Prop :=
  Sx y < 0 ∧
    ((1 < Yf y 3 2 ∧ 0 < ⟪F.N 3, V012 y⟫ ∧ ⟪F.N 3, y 2 - y 1⟫ ≤ 0) ∨
      (Yf y 3 2 < 1 ∧ (⟪y 6, wvec y⟫ < ⟪y 4, wvec y⟫ ∨ ⟪y 6, wvec y⟫ < ⟪y 3, wvec y⟫)))

open Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.G13Corner7Proof Minimality.ChainTails3 Minimality.T24.Sym in
/-- **`G12CellCRem3S`**: the smallest remainder: the only analytic content left is `Sx < 0` at the mirror
(plus `N3.V012 > 0`, `N3.E1 <= 0` when `r > 1`; the z-clause when `r < 1`). -/
def G12CellCRem3S : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → omega3 x ≤ 1 → H3_num (x ∘ pi24) ≤ 0 →
    ¬ CellCScalarsS (x ∘ pi24) (sym24 F) → IsRupert (univ.image x)

open Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.G13Corner7Proof Minimality.ChainTails3 Minimality.T24.Sym in
theorem cellCRem2_of_rem3S (h : G12CellCRem3S) : G12CellCRem2 := by
  intro x F s τ hG h1 h2 ho hH _
  by_cases hc : CellCScalarsS (x ∘ pi24) (sym24 F)
  · by_contra hR
    have hCR' := coreRest_mirror hG.1 hR
    obtain ⟨h9, hcase⟩ := hc
    refine hR (isRupert_of_comp_pi24 (rupert_of_condsB (sym24 F) (chamber24_of_hole hCR') hCR'.1
      hCR'.2.1.1.1 hG.2.2.2 ⟨h9, ?_⟩))
    rcases hcase with ⟨h7, hV, hE⟩ | h
    · exact Or.inl ⟨h7, n3W_pos_of_v012 (sym24 F) hCR'.1 hCR'.2.1.1.1 hG.2.2.2 hV hE⟩
    · exact Or.inr h
  · exact h x F s τ hG h1 h2 ho hH hc

end Minimality.G12CellC2
