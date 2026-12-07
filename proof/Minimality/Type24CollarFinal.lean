/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24CollarFacts
public import Minimality.Type24CollarValidCore

@[expose] public section

/-!
# Collar cover with the five validity Props discharged (`Type24CollarFinal`)

The Props `CollarValidX'` of `Type24CollarWireG1` are proved from `CollarFacts` + `CollarValidCore`.  The cores need
strict facts beyond `CollarPre'` (`PhiB > 0` for FA, `g1 > 0` for G, `PhiA, PhiB > 0` for J), so the variants
`CollarValidX''` take them as extra premises and `collar_cover_final_v` takes the strict versions of `hg1`, `hPhiA`,
`hPhiB`.  Carried: only `CollarOpenI2Low'`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Minimality.T24.CollarFinal

open scoped RealInnerProductSpace
open Finset Matrix Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarI1
  Minimality.T24.CollarI1T Minimality.T24.CollarA2T Minimality.T24.TailFinal
  Minimality.T24.TailCollar Minimality.T24.CollarI2 Minimality.T24.CollarA2
  Minimality.T24.CollarA2S Minimality.T24.CollarWire Minimality.T24.CollarWireG1
  Minimality.T24.CollarFacts

/-- strict `g1` as a polynomial. -/
theorem g1_det_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hg1 : F.f 4 (x 3) < F.f 4 (x 2)) :
    let Y := frameY x 1 0 2 6
    0 < -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h1 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det = -Y 4 1 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_6 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have hb4 : 0 < Y 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 4 0 4 6 1 3 2
    (by decide) (by decide) (by decide)
  have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have h32 : ⟪F.N 4, x 3 - x 2⟫ < 0 := by rw [F.inner_sub]; linarith
  rw [h1] at hcr
  by_contra hh; push Not at hh
  nlinarith [mul_pos hb4 (neg_pos.2 h32), mul_nonneg_of_nonpos_of_nonpos hh hf1.le]

theorem collarFactS_g1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hg1 : F.f 4 (x 3) < F.f 4 (x 2))
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < -a3*b4 + a4*b3 - a4 + b3*c4 - b3 - b4*c3 - c4 + 1 := by
  have hd := g1_det_pos F hg1
  simp only at hd
  rw [hY] at hd
  exact collarPosOf one_pos hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFactS_PhiA {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    (hP : 0 < PhiA (frameY x 1 0 2 6))
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4 := by
  have ht := h.ht
  rw [hY] at hP
  exact collarPosOf ht hP (by simp only [PhiA, collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFactS_PhiB {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    (hP : 0 < PhiB (frameY x 1 0 2 6))
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4 := by
  have ht := h.ht
  rw [hY] at hP
  exact collarPosOf ht hP (by simp only [PhiB, collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarValidFA_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : CollarPre' F s t)
    (hB : 0 < PhiB (frameY x 1 0 2 6)) :
    ∃ q s0, PivValid (frameY x 1 0 2 6) cycFA (rhoFA (frameY x 1 0 2 6)) (sigFA (frameY x 1 0 2 6)) q s0 := by
  obtain ⟨a3, b3, c3, a4, b4, c4, hY⟩ := collar_bridge F h.ht h.hx3
  rw [hY]
  exact CollarValid.validFA_core a3 b3 c3 a4 b4 c4 s t (h0163 := collarFact_b0163 h hY) (h0164 := collarFact_b0164 h hY) (h0165 := collarFact_b0165 h hY) (h0253 := collarFact_b0253 h hY) (h0256 := collarFact_b0256 h hY) (h0346 := collarFact_b0346 h hY) (h1263 := collarFact_b1263 h hY) (h2356 := collarFact_b2356 h hY) (h2360 := collarFact_b2360 h hY) (h2364 := collarFact_b2364 h hY) (hs := collarFact_s h hY) (ht := collarFact_t h hY) (htm1 := collarFact_t_sub_one h hY) (hstm1 := collarFact_s_add_t_sub_one h hY) (hb3m1 := collarFact_b3_sub_one h hY) (hb3c3m1 := collarFact_b3_add_c3_sub_one h hY) (PhiBs := collarFactS_PhiB h hB hY)

theorem collarValidFD_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : CollarPre' F s t)
     :
    ∃ q s0, PivValid (frameY x 1 0 2 6) cycFD (rhoFD (frameY x 1 0 2 6)) (sigFD (frameY x 1 0 2 6)) q s0 := by
  obtain ⟨a3, b3, c3, a4, b4, c4, hY⟩ := collar_bridge F h.ht h.hx3
  rw [hY]
  exact CollarValid.validFD_core a3 b3 c3 a4 b4 c4 s t (h0123 := collarFact_b0123 h hY) (h0124 := collarFact_b0124 h hY) (h0125 := collarFact_b0125 h hY) (h0164 := collarFact_b0164 h hY) (h0254 := collarFact_b0254 h hY) (h0341 := collarFact_b0341 h hY) (h0346 := collarFact_b0346 h hY) (h0462 := collarFact_b0462 h hY) (h1264 := collarFact_b1264 h hY) (h2360 := collarFact_b2360 h hY) (h2364 := collarFact_b2364 h hY) (h3461 := collarFact_b3461 h hY) (g1 := collarFact_g1 h hY) (g3 := collarFact_g3 h hY) (ht := collarFact_t h hY) (htm1 := collarFact_t_sub_one h hY) (hstm1 := collarFact_s_add_t_sub_one h hY) (hc4m1 := collarFact_c4_sub_one h hY)

theorem collarValidG_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : CollarPre' F s t)
    (hg1s : F.f 4 (x 3) < F.f 4 (x 2)) :
    ∃ q s0, PivValid (frameY x 1 0 2 6) cycFA (rhoG (frameY x 1 0 2 6)) (sigG (frameY x 1 0 2 6)) q s0 := by
  obtain ⟨a3, b3, c3, a4, b4, c4, hY⟩ := collar_bridge F h.ht h.hx3
  rw [hY]
  exact CollarValid.validG_core a3 b3 c3 a4 b4 c4 s t (h0123 := collarFact_b0123 h hY) (h0125 := collarFact_b0125 h hY) (h0164 := collarFact_b0164 h hY) (h0251 := collarFact_b0251 h hY) (h0254 := collarFact_b0254 h hY) (h0346 := collarFact_b0346 h hY) (h0451 := collarFact_b0451 h hY) (h0456 := collarFact_b0456 h hY) (h0462 := collarFact_b0462 h hY) (h2351 := collarFact_b2351 h hY) (h2356 := collarFact_b2356 h hY) (h2361 := collarFact_b2361 h hY) (h2364 := collarFact_b2364 h hY) (h3461 := collarFact_b3461 h hY) (g3 := collarFact_g3 h hY) (mg6 := collarFact_neg_g6 h hY) (hs := collarFact_s h hY) (ht := collarFact_t h hY) (htm1 := collarFact_t_sub_one h hY) (hstm1 := collarFact_s_add_t_sub_one h hY) (hcc := collarFact_c3t_c4s h hY) (g1s := collarFactS_g1 hg1s hY)

theorem collarValidJ_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : CollarPre' F s t)
    (hJ : F.f 3 (x 2) < F.f 3 (x 6)) (hA : 0 < PhiA (frameY x 1 0 2 6)) (hB : 0 < PhiB (frameY x 1 0 2 6)) :
    ∃ q s0, PivValid (frameY x 1 0 2 6) cycJ (rhoJ (frameY x 1 0 2 6)) (sigJ (frameY x 1 0 2 6)) q s0 := by
  obtain ⟨a3, b3, c3, a4, b4, c4, hY⟩ := collar_bridge F h.ht h.hx3
  rw [hY]
  exact CollarValid.validJ_core a3 b3 c3 a4 b4 c4 s t (h0124 := collarFact_b0124 h hY) (h0125 := collarFact_b0125 h hY) (h0254 := collarFact_b0254 h hY) (h0341 := collarFact_b0341 h hY) (h0346 := collarFact_b0346 h hY) (h0462 := collarFact_b0462 h hY) (h1263 := collarFact_b1263 h hY) (h1264 := collarFact_b1264 h hY) (h1265 := collarFact_b1265 h hY) (h2351 := collarFact_b2351 h hY) (h2356 := collarFact_b2356 h hY) (h2360 := collarFact_b2360 h hY) (h2364 := collarFact_b2364 h hY) (hs := collarFact_s h hY) (ht := collarFact_t h hY) (hstm1 := collarFact_s_add_t_sub_one h hY) (hcc := collarFact_c3t_c4s h hY) (ha3Z := collarFact_a3Z_sub_one h hY hJ) (PhiAs := collarFactS_PhiA h hA hY) (PhiBs := collarFactS_PhiB h hB hY)

theorem collarValidK_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : CollarPre' F s t)
     :
    ∃ q s0, PivValid (frameY x 1 0 2 6) c04625 (rhoK (frameY x 1 0 2 6)) (sigK (frameY x 1 0 2 6)) q s0 := by
  obtain ⟨a3, b3, c3, a4, b4, c4, hY⟩ := collar_bridge F h.ht h.hx3
  rw [hY]
  exact CollarValid.validK_core a3 b3 c3 a4 b4 c4 s t (h0123 := collarFact_b0123 h hY) (h0125 := collarFact_b0125 h hY) (h0163 := collarFact_b0163 h hY) (h0164 := collarFact_b0164 h hY) (h0254 := collarFact_b0254 h hY) (h0341 := collarFact_b0341 h hY) (h0346 := collarFact_b0346 h hY) (h0351 := collarFact_b0351 h hY) (h0462 := collarFact_b0462 h hY) (h1263 := collarFact_b1263 h hY) (h2356 := collarFact_b2356 h hY) (h2360 := collarFact_b2360 h hY) (h2361 := collarFact_b2361 h hY) (h2364 := collarFact_b2364 h hY) (h3461 := collarFact_b3461 h hY) (g3 := collarFact_g3 h hY) (g5 := collarFact_g5 h hY) (mg6 := collarFact_neg_g6 h hY) (hs := collarFact_s h hY) (ht := collarFact_t h hY) (htm1 := collarFact_t_sub_one h hY) (hstm1 := collarFact_s_add_t_sub_one h hY) (hc3m1 := collarFact_c3_sub_one h hY) (hb3c3m1 := collarFact_b3_add_c3_sub_one h hY) (PhiA := collarFact_PhiA h hY)


/-- Variants of the validity Props with the strict facts as extra premises. -/
def CollarValidFA'' (x : Fin 7 → ℝ³) : Prop :=
  ∀ (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CollarPre' F s t → 0 < PhiB (frameY x 1 0 2 6) →
    ∃ q s0, PivValid (frameY x 1 0 2 6) cycFA (rhoFA (frameY x 1 0 2 6))
      (sigFA (frameY x 1 0 2 6)) q s0
def CollarValidFD'' (x : Fin 7 → ℝ³) : Prop :=
  ∀ (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CollarPre' F s t →
    ∃ q s0, PivValid (frameY x 1 0 2 6) cycFD (rhoFD (frameY x 1 0 2 6))
      (sigFD (frameY x 1 0 2 6)) q s0
def CollarValidG'' (x : Fin 7 → ℝ³) : Prop :=
  ∀ (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CollarPre' F s t → F.f 4 (x 3) < F.f 4 (x 2) →
    ∃ q s0, PivValid (frameY x 1 0 2 6) cycFA (rhoG (frameY x 1 0 2 6))
      (sigG (frameY x 1 0 2 6)) q s0
def CollarValidK'' (x : Fin 7 → ℝ³) : Prop :=
  ∀ (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CollarPre' F s t →
    ∃ q s0, PivValid (frameY x 1 0 2 6) c04625 (rhoK (frameY x 1 0 2 6))
      (sigK (frameY x 1 0 2 6)) q s0
def CollarValidJ'' (x : Fin 7 → ℝ³) : Prop :=
  ∀ (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CollarPre' F s t → F.f 3 (x 2) < F.f 3 (x 6) →
    0 < PhiA (frameY x 1 0 2 6) → 0 < PhiB (frameY x 1 0 2 6) →
    ∃ q s0, PivValid (frameY x 1 0 2 6) cycJ (rhoJ (frameY x 1 0 2 6))
      (sigJ (frameY x 1 0 2 6)) q s0

theorem collarValidFA'' (x : Fin 7 → ℝ³) : CollarValidFA'' x := fun F _ _ h hB => collarValidFA_of F h hB
theorem collarValidFD'' (x : Fin 7 → ℝ³) : CollarValidFD'' x := fun F _ _ h => collarValidFD_of F h
theorem collarValidG'' (x : Fin 7 → ℝ³) : CollarValidG'' x := fun F _ _ h hg => collarValidG_of F h hg
theorem collarValidK'' (x : Fin 7 → ℝ³) : CollarValidK'' x := fun F _ _ h => collarValidK_of F h
theorem collarValidJ'' (x : Fin 7 → ℝ³) : CollarValidJ'' x :=
  fun F _ _ h hJ hA hB => collarValidJ_of F h hJ hA hB

theorem level0_nonposF {r : Fin 2 → ℝ} (h : ¬ LexPosL r) : r 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  exact h ⟨0, fun l' hl' => absurd hl' (by simp), hlt⟩

theorem level0_nonnegF {r : Fin 2 → ℝ} (h : LexPosL r) : 0 ≤ r 0 := by
  obtain ⟨l, hl0, hlpos⟩ := h
  fin_cases l
  · exact hlpos.le
  · exact (hl0 0 (by decide)).ge

theorem ff4F {P : Fin 4 → Prop} (h : ∃ i : Fin 4, ¬ P i) :
    ∃ i : Fin 4, (∀ o : Fin 4, o < i → P o) ∧ ¬ P i := by
  by_cases h0 : P 0
  · by_cases h1 : P 1
    · by_cases h2 : P 2
      · by_cases h3 : P 3
        · obtain ⟨i, hi⟩ := h
          fin_cases i <;> contradiction
        · refine ⟨3, fun o ho => ?_, h3⟩
          fin_cases o <;> first | exact h0 | exact h1 | exact h2 | exact absurd ho (by decide)
      · refine ⟨2, fun o ho => ?_, h2⟩
        fin_cases o <;> first | exact h0 | exact h1 | exact absurd ho (by decide)
    · refine ⟨1, fun o ho => ?_, h1⟩
      fin_cases o <;> first | exact h0 | exact absurd ho (by decide)
  · exact ⟨0, fun o ho => absurd ho (by simp), h0⟩

/-! ### The wiring theorem -/

theorem collar_L2res_v {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1s : F.f 4 (x 3) < F.f 4 (x 2))
    (hg3s : F.f 6 (x 6) < F.f 6 (x 4))
    (hg5s : F.f 2 (x 3) < F.f 2 (x 6))
    (hg6neg : F.f 8 (x 5) < F.f 8 (x 2))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hPhiAs : 0 < PhiA (frameY x 1 0 2 6)) (hPhiBs : 0 < PhiB (frameY x 1 0 2 6))
    (hOpen : CollarOpenI2Low' x) :
    F.f 8 (x 5) < F.f 8 (x 2) →
      (¬ ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
        pairG (frameGram x 1 0 2 6) (rowsL1_lex x 1 0 2 6 o l)) →
      (∀ o : Fin 4, LexPosL fun l : Fin 2 =>
        pairG (frameGram x 1 0 2 6) (rowsL2_lex x 1 0 2 6 o l)) →
      ¬ (F.f 8 (x 2) < F.f 8 (x 0) ∧
          ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
            pairG (frameGram x 1 0 2 6) (rowsV1_lex x 1 0 2 6 o l)) →
      ¬ (F.f 4 (x 3) < F.f 4 (x 2) ∧
          ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
            pairG (frameGram x 1 0 2 6) (rowsV2_lex x 1 0 2 6 o l)) →
      IsRupert (univ.image x) := by
  intro _ h1 h2 hV1 hV2
  have hPhiA := hPhiAs.le
  have hPhiB := hPhiBs.le
  have hg1 := hg1s.le
  have hpre : CollarPre' F s t := ⟨hC, hs, ht, hx3, hg1, hg3s, hg5s, hg6neg, hPhiA, hPhiB⟩
  have hE := frameE_det_ne_of_fac F
  have hex1 : ∃ i : Fin 4, ¬ LexPosL fun l : Fin 2 =>
      pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 i l) := by
    push Not at h1
    obtain ⟨o, ho⟩ := h1
    fin_cases o
    · exact ⟨0, ho⟩
    · exact ⟨2, ho⟩
    · exact ⟨1, ho⟩
    · exact ⟨3, ho⟩
  obtain ⟨i, hhold1, hfail1⟩ := ff4F hex1
  have hL2 : ∀ j : Fin 4, 0 ≤ pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 j 0) :=
    fun j => level0_nonnegF (h2 (![0, 1, 3, 2] j))
  have hlev := level0_nonposF hfail1
  fin_cases i
  · exact Minimality.T24.TailCollarA0.tailA0_core_collar F hC hs ht hx3 hg1 hg3s.le hg5s.le
      hPhiA hPhiB hE hGo hlev
  · rcases rowOr F (k := 4) (by norm_num) cycFA cycFA_inj (collarValidFA'' x F s t hpre hPhiBs) with hFA | hR
    · rcases rowOr F (k := 4) (by norm_num) cycFD cycFD_inj (collarValidFD'' x F s t hpre) with hFD | hR
      · exact absurd (collar_i1_empty_C F hC hs ht hx3 hg1 hg3s hg5s hg6neg hFA hFD hlev
          (hL2 1) (hL2 2)) id
      · exact hR
    · exact hR
  · by_cases ha3 : F.f 3 (x 2) < F.f 3 (x 6)
    · rcases rowOr F (k := 4) (by norm_num) cycFA cycFA_inj (collarValidG'' x F s t hpre hg1s) with hG | hR
      · rcases rowOr F (k := 4) (by norm_num) cycFD cycFD_inj (collarValidFD'' x F s t hpre) with hFD | hR
        · rcases rowOr F (k := 5) (by norm_num) c04625 c04625_inj (collarValidK'' x F s t hpre) with hK | hR
          · rcases rowOr F (k := 5) (by norm_num) cycJ cycJ_inj (collarValidJ'' x F s t hpre ha3 hPhiAs hPhiBs) with hJ | hR
            · exact (collar_i2_a3gt1_piv' F hs ht hx3 hg1 hg3s hg5s hg6neg ha3 hPhiA hG hFD hK hJ
                hlev).elim
            · exact hR
          · exact hR
        · exact hR
      · exact hR
    · exact hOpen F s t hpre hGo ha3 hhold1 hlev hL2 hV1 hV2
  · exact tail3_noL2 F hC hs ht hx3 hg1 hg3s.le hg5s.le hPhiA hPhiB hGo hhold1 hlev

/-- **Collar cover, final form:** `collar_cover` with `hK`, `hLa`, `h12_res`, `hL2_res`
discharged; carried: the five validity Props and the open cell `hOpen`. -/
theorem collar_cover_final_v {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1s : F.f 4 (x 3) < F.f 4 (x 2))
    (hg3s : F.f 6 (x 6) < F.f 6 (x 4))
    (hg5s : F.f 2 (x 3) < F.f 2 (x 6))
    (hg6neg : F.f 8 (x 5) < F.f 8 (x 2))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hPhiAs : 0 < PhiA (frameY x 1 0 2 6)) (hPhiBs : 0 < PhiB (frameY x 1 0 2 6))
    (hOpen : CollarOpenI2Low' x) :
    IsRupert (univ.image x) :=
  Minimality.T24.TailCollarCover.collar_cover F hC hs ht hx3 hg1s.le hg3s hg5s hg6neg hGo
    hPhiAs.le hPhiBs.le
    (Minimality.T24.TailCollarA0.hK_of_TH F hC ht hx3 hg1s.le)
    (Minimality.T24.TailCollarA0.hLa_of_TH F hC ht hx3 hg1s.le hPhiAs.le)
    (collar_L2res_v F hC hs ht hx3 hg1s hg3s hg5s hg6neg hGo hPhiAs hPhiBs hOpen)
    (Minimality.T24.Tail12Fac.tailCert_12_of_fac F hC)

end Minimality.T24.CollarFinal
