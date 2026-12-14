module

public import Minimality.G13Assembly2

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Tie: `g13_generic` with `1 < c` as the only use of `LC012Fail`, and the tie residuals re-posed
-/

namespace Minimality.G13Tie

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails6 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle
  Minimality.G13Generic Minimality.G13Kill Minimality.G13Assembly2

variable {x : Fin 7 → ℝ³}

/-- `g13_generic` with `LC012Fail`, `N7.V < 0`, `G13N8b1` replaced by `1 < c`: the ONLY place the
Fail pattern is used is to get `c > 1`; view A itself needs `N4.V > 0`, `c > 1`, weak NoAlt, NoTwoMax5. -/
theorem g13_generic_c (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hf4 : 0 < ⟪F.N 4, V012 x⟫) (hc : 1 < Yf x 4 2)
    (hW : G13WeakNoAlt x) (hM : G13NoTwoMax5Hyp x F) : IsRupert (univ.image x) := by
  have hC : CbarIn x := cbarIn_of_coreRestDomain hCR
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have hF2 := g13F2_of_b1 F hf4
  have h02 : LPA x (x 2 - x 0) := by
    refine Or.inl ?_
    have : ⟪x 0 - x 2, uViewA x⟫ < 0 := hF2
    rw [inner_sub_left] at this ⊢; linarith
  exact g13_viewA_rupert_all' F hC hc hF2 (fun _ => noAlt_of_weak hW) (tieNoAlt_of_weak hW)
    (fun h => a349_noTwoMax5 ht hch.hst hx3 h02 (hM h).1 (hM h).2)

/-- `c > 1` on `b1 ∧ LC012Fail` straight from `CoreRestDomain` (proved; `G13N8b1` by `g13N8b1_of_core`). -/
theorem c_gt_one_of_fail (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : G13b1 x F) (hfail : LC012Fail x F) : 1 < Yf x 4 2 := by
  have hch := chamber24_of_hole hCR
  have hN8 := g13N8b1_of_core F hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have hbq : Yf x 4 1 ≤ Yf x 3 1 := by
    have := hch.noCell.1.2.2.2.1
    have hq := hch.cham.qb
    simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.q] at this
    simp only [Yf]; linarith
  have hfr : Yf x 5 2 ≤ Yf x 3 2 := by
    have := hch.noCell.1.2.2.2.2.1
    have hq := hch.cham.qc
    simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.r] at this
    simp only [Yf]; linarith
  exact c_gt_one_of_b1_fail F hs ht hch.hst hx3 hbq hfr hO hb.1 hb.2 hfail
    hN8


/-- **Residual (c > 1 at ties):** on `b1` (`0 < N4.V`, `N7.V < 0`) with `LC012Tie x`, `1 < c`. -/
def G13TieC : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    G13b1 x F → LC012Tie x F → 1 < Yf x 4 2

/-- Mirror form of `G13TieC`: `c' = Yf (x ∘ pi24) 4 2`. -/
def G13TieC' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    G13b1 (x ∘ pi24) (sym24 F) → LC012Tie (x ∘ pi24) (sym24 F) → 1 < Yf (x ∘ pi24) 4 2

/-- **Residual (R1):** `BoxL1b ∧ (H3 ≤ 0 ∨ H4 ≤ 0)` with `LC012Tie x` forces `b1` at the mirror. -/
def G13TieB1L : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxL1b x F → (H3_num x ≤ 0 ∨ H4_num x ≤ 0) → LC012Tie x F → G13b1 (x ∘ pi24) (sym24 F)

/-- **Residual (R2):** mirror image: `BoxR1b ∧ (H3' ≤ 0 ∨ H4' ≤ 0)` with `LC012Tie` at the mirror forces `b1` at `x`. -/
def G13TieB1R : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxR1b x F → (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0) →
    LC012Tie (x ∘ pi24) (sym24 F) → G13b1 x F

theorem here2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : G13b1 x F) (hc : 1 < Yf x 4 2) (hp : G13Props x F) (hR : ¬ IsRupert (univ.image x)) :
    False :=
  hR (g13_generic_c F hCR hb.1 hc hp.1 hp.2)

theorem mirror2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : G13b1 (x ∘ pi24) (sym24 F)) (hc : 1 < Yf (x ∘ pi24) 4 2)
    (hp : G13Props (x ∘ pi24) (sym24 F)) (hR : ¬ IsRupert (univ.image x)) : False :=
  hR (isRupert_of_comp_pi24
    (g13_generic_c (sym24 F) (coreRest_mirror hCR hR) hb.1 hc hp.1 hp.2))

/-- **Assembly 2:** `ChainTailG13_leaf2` from weak NoAlt / NoTwoMax5 (restricted to `b1` with Fail or Tie),
`G13TieC`, `G13TieC'`, `G13TieB1L`, `G13TieB1R`.  `TieTie` and `OneSided` are not needed. -/
theorem chainTailG13_leaf2_of_props2
    (hP : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
      G13b1 x F → (LC012Fail x F ∨ LC012Tie x F) → G13Props x F)
    (hP' : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
      G13b1 (x ∘ pi24) (sym24 F) → (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
      G13Props (x ∘ pi24) (sym24 F))
    (hC : G13TieC) (hC' : G13TieC') (hL : G13TieB1L) (hR' : G13TieB1R) : ChainTailG13_leaf2 := by
  intro x F s t hCR hFC hS hCb hg1 hg2 hg3 hg4 hBox h012 h012' h126
  have hh0 : G13Hyp x F s t := ⟨hCR, hFC, hS, hCb, hg1, hg2, hg3, hg4, hBox, h012, h012', h126⟩
  have hR : ¬ IsRupert (univ.image x) := fun h => hCR.2.2.2.2.2.2.2 (Or.inl h)
  have hCRm := coreRest_mirror hCR hR
  have fx : G13b1 x F → False := fun hb => by
    have hc : 1 < Yf x 4 2 := by
      rcases h012 with hf | ht
      · exact c_gt_one_of_fail F hCR hb hf
      · exact hC x F s t hh0 hb ht
    exact here2 hCR hb hc (hP x F s t hh0 hb h012) hR
  have fm : G13b1 (x ∘ pi24) (sym24 F) → False := fun hb => by
    have hc : 1 < Yf (x ∘ pi24) 4 2 := by
      rcases h012' with hf | ht
      · exact c_gt_one_of_fail (sym24 F) hCRm hb hf
      · exact hC' x F s t hh0 hb ht
    exact mirror2 hCR hb hc (hP' x F s t hh0 hb h012') hR
  rcases hBox with ⟨h3, h7, _⟩ | ⟨h3, h7, _⟩ | ⟨h, hh⟩ | ⟨h, hh⟩
  · exact fx ⟨h3.1, h7⟩
  · exact fm ⟨h3.1, h7⟩
  · by_cases ht : LC012Tie x F
    · exact fm (hL x F s t hh0 h hh ht)
    · exact boxL1b_fail_false_of_core F hCR h ht (h012.resolve_right ht)
  · by_cases ht : LC012Tie (x ∘ pi24) (sym24 F)
    · exact fx (hR' x F s t hh0 h hh ht)
    · exact boxL1b_fail_false_of_core (sym24 F) hCRm h ht (h012'.resolve_right ht)

end Minimality.G13Tie
