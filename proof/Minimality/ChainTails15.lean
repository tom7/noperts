module

public import Minimality.ChainTails14

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# ChainTails15 — G10DU `¬S₂` branch assembly (`V2 = c012:tie_02-e-`) (`HT267`)

Assembles `CircleViews2.isRupert_of_c012_tie_02_mm_oriented` on the `¬S₂` branch
(`0 < ⟪F.N 3, V012 x⟫ ∧ ⟪F.N 8, V012 x⟫ < 0`, covering `8329/8329` points in C++):
- Main branch (`0 < ⟪F.N 6, V012 x⟫`, `8314/8329`): uses rim `r = ![0, 2, 3, 4]`,
  `a = ![0, 7, 8, 4]`, `b = ![2, 6, 3, 3]`.
  - Proved directly from `ChainTails14` + `¬S₂` + `0 < ⟪F.N 6, V012 x⟫`:
    `hfaceA 0` (`N₀`), `hfaceB 0` (`N₂`), `hfaceB 1` (`N₆`), `hfaceA 2` (`N₈`),
    `hfaceB 2` (`N₃`), `hfaceB 3` (`N₃`), and `huni` at vertex `0` (`z₂ = z₀` at level 0,
    resolved at level 1 by `v2_v1_x20_pos`).
  - Isolated as named `Prop`s (all `8314/8314` in C++):
    `StrictBoxL1a` (`N₄.V012 < 0 ∧ N₇.V012 < 0`), `Rim0234Orientation`, `Rim0234DepthUnimodal`.
- Minor branch (`⟪F.N 6, V012 x⟫ ≤ 0`, `15/8329`): isolated as `Rim02534Closed` (`15/15` in C++
  via rim `![0, 2, 5, 3, 4]`).
-/

namespace Minimality.ChainTails15

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.CircleViews2 Minimality.ChainTails14

/-- `¬S₂` at `V2 = c012:tie_02-e-` (`8329/10780` of `G10DU_leaf2`, `0` misses for `V2`). -/
public def NotS2_V2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 3, V012 x⟫ ∧ ⟪F.N 8, V012 x⟫ < 0

/-- Strict `BoxL1a` facings (`8329/8329` on `¬S₂` in C++). -/
public def StrictBoxL1a (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 4, V012 x⟫ < 0 ∧ ⟪F.N 7, V012 x⟫ < 0

/-- Rim `0-2-3-4` edge orientations (`det3 < 0`, `8314/8314` on `¬S₂ ∧ N₆.V012 > 0` in C++). -/
public def Rim0234Orientation (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  let r : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
  let a : ZMod 4 → Fin 9 := ![0, 7, 8, 4]
  let b : ZMod 4 → Fin 9 := ![2, 6, 3, 3]
  ∀ i : ZMod 4, Minimality.det3 (x (r (i + 1)) - x (r i)) (F.N (a i)) (F.N (b i)) < 0

/-- Remaining depth-order inequalities on rim `0-2-3-4` at `V012 x`
(`z₃ ≠ z₂` and `z₄ < z₃ ∨ z₄ < z₀`; `8314/8314` on `¬S₂ ∧ N₆.V012 > 0` in C++). -/
public def Rim0234DepthUnimodal (x : Fin 7 → ℝ³) : Prop :=
  (⟪x 3 - x 2, V012 x⟫ < 0 ∨ 0 < ⟪x 3 - x 2, V012 x⟫) ∧
  (⟪x 4 - x 3, V012 x⟫ < 0 ∨ ⟪x 4 - x 0, V012 x⟫ < 0)

/-- Minor branch `⟪F.N 6, V012 x⟫ ≤ 0` (`15/8329` on `¬S₂`, closed by rim `0-2-5-3-4` in C++). -/
public def Rim02534Closed (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 6, V012 x⟫ ≤ 0 → IsRupert (univ.image x)

private theorem r0234_inj : Function.Injective (![0, 2, 3, 4] : ZMod 4 → Fin 7) := by
  decide

private theorem r0234_a_mem : ∀ i : ZMod 4,
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i) ∧
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0234_b_mem : ∀ i : ZMod 4,
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i) ∧
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

/-- Main `¬S₂` branch (`0 < ⟪F.N 6, V012 x⟫`, `8314/8329` in C++):
assembles `isRupert_of_c012_tie_02_mm_oriented` on rim `![0, 2, 3, 4]`. -/
public theorem g10du_closed_of_not_S2_n6_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hOB : OB1 x) (hNotS2 : NotS2_V2 x F) (hn6 : 0 < ⟪F.N 6, V012 x⟫)
    (hStrict : StrictBoxL1a x F) (hRim : Rim0234Orientation x F)
    (hUni : Rim0234DepthUnimodal x) :
    IsRupert (univ.image x) := by
  obtain ⟨c, hc0, hu⟩ := v2_u0_pos_smul_V012 F hOB
  let u₀ := orientSign x • Minimality.cross (F.N 0) (x 2 - x 0)
  let v₁ := Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)
  let v₂ := -(F.N 0)
  have hu_eq : u₀ = c • V012 x := hu
  have hfaceA : ∀ i : ZMod 4,
      LexPos3 (-⟪F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i), u₀⟫)
              (-⟪F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i), v₁⟫)
              (-⟪F.N ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i), v₂⟫) := by
    intro i
    fin_cases i
    · -- i = 0, facet 0: N₀.u₀ = 0, N₀.v₁ = 0, -N₀.v₂ = |N₀|² > 0
      have h0u : -⟪F.N 0, u₀⟫ = 0 := by
        rw [hu_eq, real_inner_smul_right, v012_f0_eq_zero F, mul_zero, neg_zero]
      have h0v1 : -⟪F.N 0, v₁⟫ = 0 := by
        dsimp [v₁]
        have h : ⟪F.N 0, Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)⟫ = 0 := by
          simp only [Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
          ring
        rw [h, neg_zero]
      have h0v2 : 0 < -⟪F.N 0, v₂⟫ := by
        dsimp [v₂]
        rw [inner_neg_right, neg_neg]
        exact nn24 F 0
      exact Or.inr ⟨h0u, Or.inr ⟨h0v1, h0v2⟩⟩
    · -- i = 1, facet 7: StrictBoxL1a
      exact Or.inl (by
        rw [hu_eq, real_inner_smul_right]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hStrict.2))
    · -- i = 2, facet 8: ¬S₂
      exact Or.inl (by
        rw [hu_eq, real_inner_smul_right]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hNotS2.2))
    · -- i = 3, facet 4: StrictBoxL1a
      exact Or.inl (by
        rw [hu_eq, real_inner_smul_right]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hStrict.1))
  have hfaceB : ∀ i : ZMod 4,
      LexPos3 ⟪F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i), u₀⟫
              ⟪F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i), v₁⟫
              ⟪F.N ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i), v₂⟫ := by
    intro i
    fin_cases i
    · -- i = 0, facet 2: v012_f2_pos
      exact Or.inl (by
        rw [hu_eq, real_inner_smul_right]
        exact mul_pos hc0 (v012_f2_pos F hOB))
    · -- i = 1, facet 6: hn6
      exact Or.inl (by
        rw [hu_eq, real_inner_smul_right]
        exact mul_pos hc0 hn6)
    · -- i = 2, facet 3: ¬S₂
      exact Or.inl (by
        rw [hu_eq, real_inner_smul_right]
        exact mul_pos hc0 hNotS2.1)
    · -- i = 3, facet 3: ¬S₂
      exact Or.inl (by
        rw [hu_eq, real_inner_smul_right]
        exact mul_pos hc0 hNotS2.1)
  refine isRupert_of_c012_tie_02_mm_oriented F (by decide : 3 ≤ 4) ![0, 2, 3, 4] r0234_inj
    ![0, 7, 8, 4] ![2, 6, 3, 3] r0234_a_mem r0234_b_mem hRim hfaceA hfaceB ?_
  -- Depth unimodality on ![0, 2, 3, 4]
  have h0_lt_2 : LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫ := by
    have h0 : ⟪x 2 - x 0, u₀⟫ = 0 := by
      rw [hu_eq, real_inner_smul_right, v012_x20_eq_zero x, mul_zero]
    exact Or.inr ⟨h0, Or.inl (v2_v1_x20_pos F)⟩
  rcases hUni.1 with hz32 | hz23
  · -- Peak at index 1 (vertex 2)
    refine ⟨1, fun i hi => ?_⟩
    fin_cases i
    · refine Or.inr ?_; change LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫; exact h0_lt_2
    · exact False.elim (hi rfl)
    · refine Or.inl (Or.inl ?_)
      change 0 < ⟪x 2 - x 3, u₀⟫
      rw [show x 2 - x 3 = -(x 3 - x 2) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
      exact mul_pos hc0 (neg_pos.mpr hz32)
    · rcases hUni.2 with hz43 | hz40
      · refine Or.inl (Or.inl ?_)
        change 0 < ⟪x 3 - x 4, u₀⟫
        rw [show x 3 - x 4 = -(x 4 - x 3) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
        exact mul_pos hc0 (neg_pos.mpr hz43)
      · refine Or.inr (Or.inl ?_)
        change 0 < ⟪x 0 - x 4, u₀⟫
        rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
        exact mul_pos hc0 (neg_pos.mpr hz40)
  · -- Peak at index 2 (vertex 3)
    refine ⟨2, fun i hi => ?_⟩
    fin_cases i
    · refine Or.inr ?_; change LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫; exact h0_lt_2
    · refine Or.inr (Or.inl ?_)
      change 0 < ⟪x 3 - x 2, u₀⟫
      rw [hu_eq, real_inner_smul_right]
      exact mul_pos hc0 hz23
    · exact False.elim (hi rfl)
    · rcases hUni.2 with hz43 | hz40
      · refine Or.inl (Or.inl ?_)
        change 0 < ⟪x 3 - x 4, u₀⟫
        rw [show x 3 - x 4 = -(x 4 - x 3) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
        exact mul_pos hc0 (neg_pos.mpr hz43)
      · refine Or.inr (Or.inl ?_)
        change 0 < ⟪x 0 - x 4, u₀⟫
        rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
        exact mul_pos hc0 (neg_pos.mpr hz40)

/-- Full `¬S₂` theorem combining `0 < ⟪F.N 6, V012 x⟫` (`8314/8329`) and
`⟪F.N 6, V012 x⟫ ≤ 0` (`15/8329`). -/
public theorem g10du_closed_of_not_S2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hOB : OB1 x) (hNotS2 : NotS2_V2 x F)
    (hPos : 0 < ⟪F.N 6, V012 x⟫ →
      StrictBoxL1a x F ∧ Rim0234Orientation x F ∧ Rim0234DepthUnimodal x)
    (hNeg : Rim02534Closed x F) :
    IsRupert (univ.image x) := by
  by_cases hn6 : 0 < ⟪F.N 6, V012 x⟫
  · obtain ⟨hS, hR, hU⟩ := hPos hn6
    exact g10du_closed_of_not_S2_n6_pos F hOB hNotS2 hn6 hS hR hU
  · exact hNeg (not_lt.mp hn6)

end Minimality.ChainTails15
