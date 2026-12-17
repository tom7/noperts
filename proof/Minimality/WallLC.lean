module

public import Minimality.WallEdges
public import Minimality.Type24Kenobi

/-!
# HT397: `LC012_02` (`f = 0, a = 0, b = 2, c = 1`) on `WallN2Edges` and `WallN4Edges`

On `WallN2Edges` and `WallN4Edges`, the `f = 0` level-chord closer `LC012_02` (`LCRows F 0 0 2 1`,
view `m = footVec (x 0) (x 2) (x 1)`, dominant rim `0 - 2 - 3 - 6 - 4`) closes 89% of
`WallN2Edges` and 99% of `WallN4Edges` points.

This file defines `WallLC012Guards x F` (the orientation, rim-edge, and cyclic-unimodal
guards for `r = ![0, 2, 3, 6, 4]`), proves `lcTriAny_of_wallLC012Guards : WallLC012Guards x F →
LCTriAny F`, and reduces both `WallEdges.WallN2Edges` and `WallEdges.WallN4Edges` to the
guard-failure residue `¬ WallLC012Guards x F`.
-/

@[expose] public section

namespace Minimality.WallLC

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.T24.Kenobi Minimality.B17 Minimality.LCCell Minimality.TailK2Close Minimality.T24.Corner
open Minimality.H24K.SAT (OB1)

/-- The dominant 5-rim `0 - 2 - 3 - 6 - 4` for `LC012_02`. -/
def rim02364 : ZMod 5 → Fin 7 := ![0, 2, 3, 6, 4]

/-- Exact guard bundle for `LC012_02` (`LCRows F 0 0 2 1`) along `rim02364`. -/
def WallLC012Guards (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ σ s : ℝ, (σ = 1 ∨ σ = -1) ∧
    0 < σ * det3 (F.N 0) (x 2 - x 0) (footVec (x 0) (x 2) (x 1)) ∧
    0 < s * det3 (x 2 - x 0) (x 1 - x 0) (F.N 0) ∧
    (∀ i : ZMod 5, i ≠ 0 → ∀ q : Fin 7, x q ≠ x (rim02364 i) → x q ≠ x (rim02364 (i + 1)) →
      0 < σ * det3 (x (rim02364 (i + 1)) - x (rim02364 i)) (x q - x (rim02364 i))
        (footVec (x 0) (x 2) (x 1))) ∧
    IsCyclicUnimodal (skipAt (fun i => ⟪x (rim02364 i), footVec (x 0) (x 2) (x 1)⟫) 0)

theorem lc012_02_of_guards {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h : WallLC012Guards x F) : LC012_02 F := by
  obtain ⟨σ, s, hσ, hdir, hF1, hR, hU⟩ := h
  refine ⟨4, inferInstance, rim02364, σ, s, by norm_num, hσ, rfl, rfl, hdir, ?_, hR, hU⟩
  intro q hq hq0 hq2
  have hmem : q = 0 ∨ q = 1 ∨ q = 2 := by
    fin_cases q <;> simp_all [s0x_S24]
  rcases hmem with rfl | rfl | rfl
  · exact absurd rfl hq0
  · exact hF1
  · exact absurd rfl hq2

theorem lcTriAny_of_wallLC012Guards {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h : WallLC012Guards x F) : LCTriAny F :=
  lcTriAny_of_012_02 F (lc012_02_of_guards F h)

/-- Reduction of `WallN2Edges` to the `¬ WallLC012Guards` residue. -/
theorem wallN2Edges_of_guard_fail
    (h : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → ¬ U36g.Residue236 F →
      ⟪F.N 2, Tie236.Vv x⟫ = 0 → 0 ≤ ⟪F.N 4, Tie236.Vv x⟫ →
      ¬ (LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 0 2 ∨
         LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 6 4 ∨
         LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 0 4) →
      ¬ (⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫ ∧ ⟪x 6 - x 2, x 0 - x 2⟫ < 0) →
      WallEdges.EdgeHyp x F → ¬ WallLC012Guards x F → False) :
    WallEdges.WallN2Edges := by
  intro x F s t hCR hq hr hR h2 h4 hh hc he
  have hL : ¬ LCTriAny F := hCR.2.2.1
  exact h x F s t hCR hq hr hR h2 h4 hh hc he (fun hg => hL (lcTriAny_of_wallLC012Guards F hg))

/-- Reduction of `WallN4Edges` to the `¬ WallLC012Guards` residue. -/
theorem wallN4Edges_of_guard_fail
    (h : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → ¬ U36g.Residue236 F →
      ⟪F.N 4, Tie236.Vv x⟫ = 0 → 0 ≤ ⟪F.N 2, Tie236.Vv x⟫ →
      ¬ (LL x (Tie236.Vv x) (x 2 - x 6) (-F.N 7) 2 5 ∨
         LL x (Tie236.Vv x) (x 2 - x 6) (-F.N 7) 0 6 ∨
         LL x (Tie236.Vv x) (x 2 - x 6) (-F.N 7) 0 5) →
      ¬ (⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫ ∧ ⟪x 2 - x 6, x 0 - x 6⟫ < 0) →
      WallEdges.EdgeHyp4 x F → ¬ WallLC012Guards x F → False) :
    WallEdges.WallN4Edges := by
  intro x F s t hCR hq hr hR h4 h2 hh hc he
  have hL : ¬ LCTriAny F := hCR.2.2.1
  exact h x F s t hCR hq hr hR h4 h2 hh hc he (fun hg => hL (lcTriAny_of_wallLC012Guards F hg))

/-! ## Guard residue from the existing `LC012Fail` / `LC012Tie` machinery

`lc012_or_fail_core` (FootView126) already shows, for every `CoreRestDomain` point, that
`LCTriAny F ∨ LexAny F ∨ LC012Fail x F ∨ LC012Tie x F`.  So on both walls the guards of `LC012_02`
reduce to the explicit inner-product predicate `LC012Fail ∨ LC012Tie` (facings `⟪N i, V012 x⟫`
and `h012` heights, FootView012 / FootView012b); the wall hypotheses are not needed for that step. -/

/-- The guard residue: some guard of `LC012_02` fails (explicit inner products: signs of
`⟪F.N i, V012 x⟫`, `i = 3, 4, 6, 7, 8`, and `h012` heights), or a tie occurs. -/
def WallGuardFail (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  FootView012.LC012Fail x F ∨ FootView012b.LC012Tie x F

/-- Core step: on `CoreRestDomain`, the guard residue holds. -/
theorem wallGuardFail_of_core {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) : WallGuardFail x F :=
  ((FootView126.lc012_or_fail_core hCR.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
    hCR.2.1.1.2.1).resolve_left hCR.2.2.1).resolve_left hCR.2.1.1.2.2.2.1

theorem wallN2Edges_of
    (h : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → ¬ U36g.Residue236 F →
      ⟪F.N 2, Tie236.Vv x⟫ = 0 → 0 ≤ ⟪F.N 4, Tie236.Vv x⟫ →
      ¬ (LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 0 2 ∨
         LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 6 4 ∨
         LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 0 4) →
      ¬ (⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫ ∧ ⟪x 6 - x 2, x 0 - x 2⟫ < 0) →
      WallEdges.EdgeHyp x F → WallGuardFail x F → False) :
    WallEdges.WallN2Edges := by
  intro x F s t hCR hq hr hR h2 h4 hh hc he
  exact h x F s t hCR hq hr hR h2 h4 hh hc he (wallGuardFail_of_core hCR)

theorem wallN4Edges_of
    (h : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → ¬ U36g.Residue236 F →
      ⟪F.N 4, Tie236.Vv x⟫ = 0 → 0 ≤ ⟪F.N 2, Tie236.Vv x⟫ →
      ¬ (LL x (Tie236.Vv x) (x 2 - x 6) (-F.N 7) 2 5 ∨
         LL x (Tie236.Vv x) (x 2 - x 6) (-F.N 7) 0 6 ∨
         LL x (Tie236.Vv x) (x 2 - x 6) (-F.N 7) 0 5) →
      ¬ (⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫ ∧ ⟪x 2 - x 6, x 0 - x 6⟫ < 0) →
      WallEdges.EdgeHyp4 x F → WallGuardFail x F → False) :
    WallEdges.WallN4Edges := by
  intro x F s t hCR hq hr hR h4 h2 hh hc he
  exact h x F s t hCR hq hr hR h4 h2 hh hc he (wallGuardFail_of_core hCR)


end Minimality.WallLC
