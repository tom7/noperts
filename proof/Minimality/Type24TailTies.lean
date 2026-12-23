/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Minimality.Type24TailEmpty
public import Minimality.Type24TailHinge
public import Minimality.Type24TailS0S60

@[expose] public section

/-!
# Type 24 tail tie branch (`Type24TailTies`, HT101)

Tied-alignment rows: `tie_240` (`j = 1`) and `tie_418` (`i = 3`), via the pivot-positivity
lemmas `pairG_pivC_pos_of_align_tie`. (The symbolic both-tied certificate identities that used to
live here were unused in the tree and were deleted; see git history.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Minimality.T24.TailTies

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell Minimality.T24.TieFighter
  Minimality.T24.TieFighterLex Minimality.LexCell Minimality.T24.TailLabels Minimality.T24.TailF2
  Minimality.T24.TailCover Minimality.T24.TailCerts Minimality.T24.TailHinge
  Minimality.T24.TailEmpty Minimality.T24.TailS410 Minimality.T24.TailS0S60

/-! ### Step 1: Pure Lean row-splitting (`not_lexPosL_two`, `tailCert_of_parts`) -/

noncomputable def G (x : Fin 7 → ℝ³) : Fin 3 → Fin 3 → ℝ := frameGram x 1 0 2 6
noncomputable def A0 (x : Fin 7 → ℝ³) (i : Fin 4) : ℝ := pairG (G x) (rowL1_note x 1 0 2 6 i 0)
noncomputable def A1 (x : Fin 7 → ℝ³) (i : Fin 4) : ℝ := pairG (G x) (rowL1_note x 1 0 2 6 i 1)
noncomputable def B0 (x : Fin 7 → ℝ³) (j : Fin 4) : ℝ := pairG (G x) (rowL2_note x 1 0 2 6 j 0)
noncomputable def B1 (x : Fin 7 → ℝ³) (j : Fin 4) : ℝ := pairG (G x) (rowL2_note x 1 0 2 6 j 1)

def Ctx (x : Fin 7 → ℝ³) (i j : Fin 4) : Prop :=
  (frameE x 1 0 2 6).det ≠ 0 ∧
  (∀ a b : Fin 3, a ≠ b → G x a b ≤ 0) ∧
  (∀ o : Fin 4, o < i →
    LexPosL (fun l : Fin 2 => pairG (G x) (rowL1_note x 1 0 2 6 o l))) ∧
  (∀ o : Fin 4, o < j →
    LexPosL (fun l : Fin 2 => pairG (G x) (rowL2_note x 1 0 2 6 o l)))

private theorem level0_nonneg_of_lexPosL {r : Fin 2 → ℝ} (h : LexPosL r) : 0 ≤ r 0 := by
  obtain ⟨l, hl0, hlpos⟩ := h
  fin_cases l
  · exact hlpos.le
  · exact (hl0 0 (by decide)).ge

private theorem pairG_pivC_pos_of_align {G : Fin 3 → Fin 3 → ℝ} (ρ σ : Fin 3 → ℝ)
    (r1 r0 : Fin 3 → Fin 3 → ℝ) (c : ℝ) (hc : 0 < c)
    (hid : ∀ a b : Fin 3, pivC ρ σ a b + c * (r1 a b - r0 a b) = 0)
    (h1 : pairG G r1 < 0) (h0 : 0 ≤ pairG G r0) :
    0 < pairG G (pivC ρ σ) := by
  have hsum : ∑ a : Fin 3, ∑ b : Fin 3, G a b * (pivC ρ σ a b + c * (r1 a b - r0 a b)) = 0 := by
    simp_rw [hid, mul_zero, Finset.sum_const_zero]
  have hexp : ∑ a : Fin 3, ∑ b : Fin 3, G a b * (pivC ρ σ a b + c * (r1 a b - r0 a b)) =
      pairG G (pivC ρ σ) + c * (pairG G r1 - pairG G r0) := by
    simp only [pairG, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [mul_left_comm (G _ _) c, ← Finset.mul_sum]
  rw [hexp] at hsum
  have hneg : c * (pairG G r1 - pairG G r0) < 0 := mul_neg_of_pos_of_neg hc (by linarith)
  linarith

private theorem not_lexPosL_of_neg {r : Fin 2 → ℝ} (h : r 0 < 0) : ¬ LexPosL r := by
  intro ⟨l, hl0, hlpos⟩
  fin_cases l
  · exact absurd hlpos h.not_gt
  · exact absurd (hl0 0 (by decide)) h.ne

/-! ### Step 2: Strict pure certificates (`tailA0, tailA1, tailA3, tailB0, tailB1`) -/

/-! ### Step 3: Tie => same certificate (`tie_240`, `tie_418`) -/

private theorem pairG_pivC_pos_of_align_tie {G : Fin 3 → Fin 3 → ℝ} (ρ σ : Fin 3 → ℝ)
    (r1 r0 : Fin 3 → Fin 3 → ℝ) (c : ℝ) (hc : 0 < c)
    (hid : ∀ a b : Fin 3, pivC ρ σ a b + c * (r1 a b - r0 a b) = 0)
    (h1 : pairG G r1 = 0) (h0 : 0 < pairG G r0) :
    0 < pairG G (pivC ρ σ) := by
  have hsum : ∑ a : Fin 3, ∑ b : Fin 3, G a b * (pivC ρ σ a b + c * (r1 a b - r0 a b)) = 0 := by
    simp_rw [hid, mul_zero, Finset.sum_const_zero]
  have hexp : ∑ a : Fin 3, ∑ b : Fin 3, G a b * (pivC ρ σ a b + c * (r1 a b - r0 a b)) =
      pairG G (pivC ρ σ) + c * (pairG G r1 - pairG G r0) := by
    simp only [pairG, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [mul_left_comm (G _ _) c, ← Finset.mul_sum]
  rw [hexp, h1] at hsum
  have hneg : 0 < c * pairG G r0 := mul_pos hc h0
  linarith

theorem tie_240 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    {i : Fin 4} (hctx : Ctx x i 1)
    (hB1eq : B0 x 1 = 0) (hB0pos : 0 < B0 x 0) :
    IsRupert (univ.image x) := by
  have hpiv := pivValid_240_of_T F hC ht hx3 hg5 (q0_TH (frameY x 1 0 2 6))
    (s0_TH (frameY x 1 0 2 6)) (s240Open_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB)
  obtain ⟨c, hc, hid⟩ := halign_240_of_T F hC ht hx3
  have hpivG := pairG_pivC_pos_of_align_tie (rho240 (frameY x 1 0 2 6)) (sig240 (frameY x 1 0 2 6))
    (rowL2_note x 1 0 2 6 1 0) (rowL2_note x 1 0 2 6 0 0) c hc hid hB1eq hB0pos
  exact pivLeaf_poly x 1 0 2 6 hctx.1 (EdgeViewLink.inj_of_fac24 F) (k := 5) (by norm_num)
    c04625 c04625_inj (rho240 (frameY x 1 0 2 6)) (sig240 (frameY x 1 0 2 6))
    (q0_TH (frameY x 1 0 2 6)) (s0_TH (frameY x 1 0 2 6))
    hpiv.1 hpiv.2.1 hpiv.2.2.1 hpiv.2.2.2 hpivG

theorem tie_418 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    {j : Fin 4} (hctx : Ctx x 3 j)
    (hA3eq : A0 x 3 = 0) (hA0pos : 0 < A0 x 0) :
    IsRupert (univ.image x) := by
  have hpiv := pivValid_418_of_T F hC ht hx3 hg1 (q0_TH (frameY x 1 0 2 6))
    (s0_TH (frameY x 1 0 2 6)) (s418Open_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB)
  obtain ⟨c, hc, hid⟩ := halign_418_of_T F
  have hpivG := pairG_pivC_pos_of_align_tie (rho418 (frameY x 1 0 2 6)) (sig418 (frameY x 1 0 2 6))
    (rowL1_note x 1 0 2 6 3 0) (rowL1_note x 1 0 2 6 0 0) c hc hid hA3eq hA0pos
  exact pivLeaf_poly x 1 0 2 6 hctx.1 (EdgeViewLink.inj_of_fac24 F) (k := 5) (by norm_num)
    c04625 c04625_inj (rho418 (frameY x 1 0 2 6)) (sig418 (frameY x 1 0 2 6))
    (q0_TH (frameY x 1 0 2 6)) (s0_TH (frameY x 1 0 2 6))
    hpiv.1 hpiv.2.1 hpiv.2.2.1 hpiv.2.2.2 hpivG

end Minimality.T24.TailTies
