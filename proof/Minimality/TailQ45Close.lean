/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.TailQ45Loci
public import Minimality.Type24OffOB1Res

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Minimality.TailQ45Close

open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Corner Minimality.TailSplit Minimality.TailK2Wire Minimality.TailFlipFacet
  Minimality.TailK2Close Minimality.TailLam2Split Minimality.T24.Q45 Minimality.TailQ45Loci
  Minimality.TailWire Minimality.T24.TailCerts Minimality.T24.OSpec Minimality.T24.M4
  Minimality.T24.ResidueRows

open scoped RealInnerProductSpace

/-! ### 1. Emptiness of the `Bs1` branch (`kJ * Ω < 0`, `s = 1`) on `ClassC` + `Q45HalfPred` -/

/-- `⟪F.N 5, x 5 - x 0⟫ < 0` forces `1 < Yf x 5 0`. -/
theorem one_lt_y50_of_n5_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hn5 : ⟪F.N 5, x 5 - x 0⟫ < 0) : 1 < Yf x 5 0 := by
  have hE := frameE_det_ne_of_fac F
  have h5 := frameY_eq_obl hE 5
  have hc5 : Yf x 5 0 = oblX0 x 5 := by
    change Frame.frameY x 1 0 2 6 5 0 = oblX0 x 5
    rw [h5]; simp
  have ev5 := fac_eval F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at ev5
  have hid : ⟪F.N 5, x 5 - x 0⟫ = (oblX0 x 5 - 1) * F.f 5 (x 0) := by
    rw [F.inner_sub, ev5]; ring
  have hf0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  rw [hid] at hn5
  have hpos : 0 < oblX0 x 5 - 1 := by nlinarith
  linarith [hc5]

/-- On `CoreRestDomain` + `Tail` + `ClassC` + `Q45HalfPred`, the `Bs1` branch
(`kJ * Ω < 0`, `s = 1`) is empty: `Q45HalfHyp` gives `1 < Yf x 5 0`, `ClassC.facing0`
gives `Yf x 3 2 < 1` (hence `Yf x 4 2 < 1`), and together these force `Dcls x < 0`,
contradicting `ClassC.hD : 0 < Dcls x`. -/
theorem bs1_empty_of_classC {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hcl : ClassC x F) (hq : Q45HalfPred F)
    (hs1 : s = 1)
    (hk_neg : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) *
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) < 0) : False := by
  have C := tailCtx_of hdom hT
  have hst : 1 < s + t := by linarith [C.facts.hst]
  have hsign := hq s t C.hs C.ht hst C.hx3
  have ha5 : ⟪F.N 5, x 5 - x 0⟫ < 0 := (hsign.1 hk_neg).1 (le_of_eq hs1)
  have hy50 : 1 < Yf x 5 0 := one_lt_y50_of_n5_neg F ha5
  have hr1 : Yf x 3 2 < 1 := r_lt_one_of_classC hcl
  have hy30 : Yf x 3 0 = Yf x 4 0 + t * (Yf x 5 0 - 1) := by
    have h := congrFun C.facts.hx3 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, C.facts.hY0,
      Matrix.cons_val_zero, hs1, one_mul] at h
    linarith
  have hy32 : Yf x 3 2 = Yf x 4 2 + t * Yf x 5 2 := by
    have h := congrFun C.facts.hx3 2
    rw [C.facts.hY0, hs1] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] at h
    have h0 : (![1, 0, 0] : Fin 3 → ℝ) 2 = 0 := by norm_num
    rw [h0] at h
    linarith
  have hy42 : Yf x 4 2 < 1 := by
    have hp52 : 0 < Yf x 5 2 := C.facts.p52
    nlinarith [mul_pos C.ht hp52]
  have hD_eq : Dcls x = -t * (Yf x 4 0 * Yf x 5 2 + (Yf x 5 0 - 1) * (1 - Yf x 4 2)) := by
    rw [Dcls_eq C.facts, hy30, hy32]
    ring
  have hp40 : 0 < Yf x 4 0 := C.facts.p40
  have hp52 : 0 < Yf x 5 2 := C.facts.p52
  have hD_neg : Dcls x < 0 := by
    rw [hD_eq]
    nlinarith [mul_pos hp40 hp52, mul_pos (sub_pos.mpr hy50) (sub_pos.mpr hy42), C.ht]
  linarith [hcl.hD]

/-! ### 2. Assembling `TailQ45CoreOpen` from the 12 still-open locus `Prop`s -/

/-- `TailLam2Split.TailQ45CoreOpen` reduced to the 12 still-open locus `Prop`s:
- `Bs1` (`TieBs1`, `S4Bs1`, `S2Bs1`) is eliminated by `bs1_empty_of_classC`.
- `S4B1..C2` and `S2B1..C2` (8 loci) are bypassed via `tieB1_of_not_hlex`..`tieC2_of_not_hlex`. -/
theorem tailQ45Core_of_open
    (hS3 : TailQ45Locus_S3Open)
    (hTB1 : TailQ45Locus_TieB1Open) (hTB2 : TailQ45Locus_TieB2Open)
    (hTC1 : TailQ45Locus_TieC1Open) (hTC2 : TailQ45Locus_TieC2Open)
    (hTCt1 : TailQ45Locus_TieCt1Open)
    (hS4Ct1 : TailQ45Locus_S4Ct1Open) (hS4J0 : TailQ45Locus_S4J0Open)
    (hS2Ct1 : TailQ45Locus_S2Ct1Open)
    (hS2J0e5 : TailQ45Locus_S2J0e5Open) (hS2J0e34 : TailQ45Locus_S2J0e34Open)
    (hS2J0e35 : TailQ45Locus_S2J0e35Open) :
    Minimality.TailLam2Split.TailQ45CoreOpen := by
  intro x F s t hdom hT hcl hq hL hL2
  have C := tailCtx_of hdom hT
  have hst : 1 < s + t := by linarith [C.facts.hst]
  have hsign := hq s t C.hs C.ht hst C.hx3
  set kJ := det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6)
  set Ω := det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)
  have h_om := omega_ne_zero F
  rcases lt_trichotomy (kJ * Ω) 0 with hk_neg | hk_zero | hk_pos
  · have h_Kplus_signs := hsign.1 hk_neg
    rcases le_or_gt s 1 with hs | hs
    · have ha5 := h_Kplus_signs.1 hs
      by_cases h6hi : max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫
      · rcases lt_or_eq_of_le hs with hs_lt | hs_eq
        · by_cases hlex : HlexB1 x
          · exact q45_B1_cell F ha5 s t C.hs C.ht hst C.hx3 hs_lt hlex
          · exact hTB1 x F s t hdom hT hcl hq hL hL2 ⟨hlex, tieB1_of_not_hlex h6hi hlex⟩
        · exact False.elim (bs1_empty_of_classC hdom hT hcl hq hs_eq hk_neg)
      · have h6lo : min ⟪x 6, x 5 - x 0⟫ ⟪x 5, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ :=
          lt_of_le_of_lt (min_le_left _ _) (not_le.mp h6hi)
        by_cases hs3 : F.f 3 (x 2) ≠ F.f 3 (x 6)
        · by_cases hs4 : ¬ Q45S4LocusJ0 F
          · by_cases hs2 : ¬ Q45S2LocusJ0_e5 x
            · exact isRupert_of_faceChordView F
                (q45_Kplus_s_le_one F ha5 s t C.hs C.ht hst C.hx3 hk_neg hs h6lo
                  (not_not.mp hs2) hs3 (not_not.mp hs4))
            · exact hS2J0e5 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs2)
          · exact hS4J0 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs4)
        · exact hS3 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs3)
    · have ha34 := h_Kplus_signs.2 hs
      by_cases h6hi : max ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫ ≤ min ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫
      · by_cases hlex : HlexB2 x
        · exact q45_B2_cell F ha34 s t C.ht C.hx3 hs hlex
        · exact hTB2 x F s t hdom hT hcl hq hL hL2 ⟨hlex, tieB2_of_not_hlex h6hi hlex⟩
      · have h6lo : min ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫ < max ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫ :=
          not_le.mp h6hi
        by_cases hs3 : F.f 3 (x 2) ≠ F.f 3 (x 6)
        · by_cases hs4 : ¬ Q45S4LocusJ0 F
          · by_cases hs2 : ¬ Q45S2LocusJ0_e34 x
            · exact isRupert_of_faceChordView F
                (q45_Kplus_s_gt_one F ha34 s t C.hs C.ht hst C.hx3 hk_neg hs h6lo
                  (not_not.mp hs2) hs3 (not_not.mp hs4))
            · exact hS2J0e34 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs2)
          · exact hS4J0 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs4)
        · exact hS3 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs3)
  · have hk0 : kJ = 0 := (mul_eq_zero.mp hk_zero).resolve_right h_om
    have hK0_signs := hsign.2.2 hk0
    by_cases hs3 : F.f 3 (x 2) ≠ F.f 3 (x 6)
    · by_cases hs4 : ¬ Q45S4LocusJ0 F
      · by_cases hs2 : ¬ Q45S2LocusJ0_e5 x
        · exact isRupert_of_faceChordView F
            (q45_K0 F hK0_signs.1 hK0_signs.2 s t C.hs C.ht hst C.hx3 hk0
              (not_not.mp hs2) hs3 (not_not.mp hs4))
        · exact hS2J0e5 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs2)
      · exact hS4J0 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs4)
    · exact hS3 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs3)
  · have h_Kminus_signs := hsign.2.1 hk_pos
    rcases le_or_gt t 1 with ht1_le | ht1_gt
    · have ha4 := h_Kminus_signs.1 ht1_le
      by_cases h2hi : max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫
      · rcases lt_or_eq_of_le ht1_le with ht_lt | ht_eq
        · by_cases hlex : HlexC1 x
          · exact q45_C1_cell F ha4 s t C.hs C.ht hst C.hx3 ht_lt hlex
          · exact hTC1 x F s t hdom hT hcl hq hL hL2 ⟨hlex, tieC1_of_not_hlex h2hi hlex⟩
        · by_cases htie : ¬ Q45TieLocusCt1 x
          · by_cases hs3 : F.f 3 (x 2) ≠ F.f 3 (x 6)
            · by_cases hs4 : ¬ Q45S4LocusCt1 F
              · by_cases hs2 : ¬ Q45S2LocusCt1 x
                · exact isRupert_of_faceChordView F
                    (q45_Ct1 F ha4 s t C.hs C.hx3 ht_eq h2hi htie
                      (not_not.mp hs2) hs3 (not_not.mp hs4))
                · exact hS2Ct1 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs2)
              · exact hS4Ct1 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs4)
            · exact hS3 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs3)
          · exact hTCt1 x F s t hdom hT hcl hq hL hL2 (not_not.mp htie)
      · have h2lo : min ⟪x 4, x 4 - x 0⟫ ⟪x 2, x 4 - x 0⟫ < max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ :=
          lt_of_le_of_lt (min_le_right _ _) (not_le.mp h2hi)
        by_cases hs3 : F.f 3 (x 2) ≠ F.f 3 (x 6)
        · by_cases hs4 : ¬ Q45S4LocusJ0 F
          · by_cases hs2 : ¬ Q45S2LocusJ0_e5 x
            · have hs2' : ∀ i j : ZMod 4, i ≠ j →
                ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, x 4 - x 0⟫ ≠ 0 ∨
                ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, x 5 - x 0⟫ ≠ 0 := by
                intro i j hij; exact ((not_not.mp hs2) i j hij).symm
              exact isRupert_of_faceChordView F
                (q45_Kminus_t_le_one F ha4 s t C.hs C.ht hst C.hx3 hk_pos ht1_le h2lo hs2' hs3
                  (not_not.mp hs4))
            · exact hS2J0e5 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs2)
          · exact hS4J0 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs4)
        · exact hS3 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs3)
    · have ha35 := h_Kminus_signs.2 ht1_gt
      by_cases h2hi : max ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫ ≤ min ⟪x 2, x 3 - x 5⟫ ⟪x 4, x 3 - x 5⟫
      · by_cases hlex : HlexC2 x
        · exact q45_C2_cell F ha35 s t C.hs C.hx3 ht1_gt hlex
        · exact hTC2 x F s t hdom hT hcl hq hL hL2 ⟨hlex, tieC2_of_not_hlex h2hi hlex⟩
      · have h2lo : min ⟪x 4, x 3 - x 5⟫ ⟪x 2, x 3 - x 5⟫ < max ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫ := by
          rw [min_comm]; exact not_le.mp h2hi
        by_cases hs3 : F.f 3 (x 2) ≠ F.f 3 (x 6)
        · by_cases hs4 : ¬ Q45S4LocusJ0 F
          · by_cases hs2 : ¬ Q45S2LocusJ0_e35 x
            · exact isRupert_of_faceChordView F
                (q45_Kminus_t_gt_one F ha35 s t C.hs C.ht hst C.hx3 hk_pos ht1_gt h2lo
                  (not_not.mp hs2) hs3 (not_not.mp hs4))
            · exact hS2J0e35 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs2)
          · exact hS4J0 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs4)
        · exact hS3 x F s t hdom hT hcl hq hL hL2 (not_not.mp hs3)

end Minimality.TailQ45Close
