module

public import Minimality.CSLCorner
public import Minimality.GenericOrthoFrame
public import Minimality.M4cType24

/-!
# Type24TieFighterAxis

Project TIE Fighter (OB1-TIE-FIGHTER.md, OB1-EDGE-STRIP.md): axis-edge split certificates on the cube-corner stratum T3.  With the three ties at x 1, the lex view along a tied edge x c - x 1 (an axis of the cube frame) has metric-free depth signs (a positive multiple of one cube coordinate) and metric-free facet pattern (2x2 crosses times the frame determinant), so a split certificate whose rows and facet signs hold as shape inequalities gives Gen.SplitAny for every metric with the ties (tieFighter_T3_axisSplit); 8 named instances cover the most frequent certificates (axis certificates exist on 273 / 400 random T3 shapes).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.Sym Minimality.T24.A8

namespace Minimality.T24.TieFighter

/-- The three tied edges at the cube corner `x 1`, as frame vectors: `x 0 - x 1`, `x 2 - x 1`, `x 6 - x 1`. -/
noncomputable def fr (x : Fin 7 → ℝ³) (c : Fin 3) : ℝ³ := x (![0, 2, 6] c) - x 1

/-- Cube-frame coordinate of `u` along the frame vector `f c` (a positive multiple of the cube coordinate). -/
noncomputable def tfY (f : Fin 3 → ℝ³) (u : ℝ³) (c : Fin 3) : ℝ := ⟪u, f c⟫

/-- 3x3 determinant of the cube coordinates. -/
noncomputable def tfDet (f : Fin 3 → ℝ³) (u v w : ℝ³) : ℝ :=
  (tfY f u 1 * tfY f v 2 - tfY f u 2 * tfY f v 1) * tfY f w 0 +
  (tfY f u 2 * tfY f v 0 - tfY f u 0 * tfY f v 2) * tfY f w 1 +
  (tfY f u 0 * tfY f v 1 - tfY f u 1 * tfY f v 0) * tfY f w 2

section frame
variable {f : Fin 3 → ℝ³} (hf : ∀ i j, i ≠ j → ⟪f i, f j⟫ = 0)

end frame

/-- `⟪N, x i - x j⟫` from incidence: zero, positive, negative. -/
theorem tf_N_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) {i j : Fin 7}
    (hi : i ∈ s0x_S24 t) (hj : j ∈ s0x_S24 t) : ⟪F.N t, x i - x j⟫ = 0 :=
  Minimality.Gen.facet_inner_zero F t hi hj

theorem tf_N_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) {i j : Fin 7}
    (hi : i ∉ s0x_S24 t) (hj : j ∈ s0x_S24 t) : ⟪F.N t, x i - x j⟫ < 0 :=
  Minimality.Gen.facet_inner_neg F t hi hj

theorem tf_N_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) {i j : Fin 7}
    (hi : i ∈ s0x_S24 t) (hj : j ∉ s0x_S24 t) : 0 < ⟪F.N t, x i - x j⟫ :=
  Minimality.Gen.facet_inner_pos F t hi hj

/-- Lexicographic positivity from a three-way case split. -/
theorem tf_lex3 {A B C : ℝ} (h : 0 < A ∨ (A = 0 ∧ 0 < B) ∨ (A = 0 ∧ B = 0 ∧ 0 < C)) : LexPos3 A B C := by
  unfold LexPos3; tauto

-- s47899_0_0 01234/40/3- ok=1

-- exact check ok=1

-- s82018_0_0 01234/23/4+ ok=1

-- exact check ok=1

-- s8095_0_0 12346/46/3+ ok=1

-- exact check ok=1

-- s12538_0_0 12346/23/4- ok=1

-- exact check ok=1

-- s82018_0_0 01634/63/4- ok=1

-- exact check ok=1

-- s48603_0_0 016435/50/4+ ok=1

-- exact check ok=1

-- s12538_0_0 01235/23/5+ ok=1

-- exact check ok=1

-- s8687_0_0 125346/25/4- ok=1

-- exact check ok=1

end Minimality.T24.TieFighter
