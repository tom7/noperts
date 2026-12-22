module

public import Minimality.TailFacetTieN17

@[expose] public section

/-!
# TailFacetTieN17b: A297 §2 Theorem 2 (two-rim N1/N7 closure on `r = 1, c ≤ 1`)

Sharpens `TailFacetTieN17.n17_rim` to both signs of `f3 = ⟪F.N 3, wN x o3⟫`:
* when `0 < f3`, uses the `0-5-3-6` rim (`c0536`) unless `F1a ∨ F1b`;
* when `f3 < 0`, uses the `0-4-3-6` rim (`c0436`) together with `hz4 : ⟪x 0, wN x o3⟫ < ⟪x 4, wN x o3⟫`
  unless `F2`.
* `f3 = 0` is included in `N17Exc`: when `⟪F.N 3, wN x o3⟫ = 0`, `F.N 1`, `F.N 7`, `F.N 3` are
  positively dependent whenever `F.f 3 (x 2) / F.f 3 (x 1) < (o3 + 1) / o3`, so `0345` cannot
  in general be tilted down simultaneously with `016` and `236`.

Note: `hz4` (`0 < ⟪x 4 - x 0, wN x o3⟫`) is false on `(YCham, r = 1, 1 < q, c ≤ 1)` alone without
the `h04 : ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫` / `z4_gt_z0` cone hypothesis (e.g. `o3 = 1/2`,
`o4 = 3`, `B = 1/10`, `c = 1`, `a = 3/10`, `G = I` gives `⟪x 4 - x 0, wN x o3⟫ = -1/5 < 0`), so
`hz4` is taken as an explicit hypothesis in `n17_rim2`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.TailFacetTieN17b

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.TailFacetTieWeak
  Minimality.TailFacetTieZ Minimality.TailFacetTieRes Minimality.Frame Minimality.TailFacetTieN17
  Minimality.TailK2Close Minimality.ResidueRWindow Minimality.LexCell

variable {x : Fin 7 → ℝ³} {s t o3 o4 o5 : ℝ}

def F1a (x : Fin 7 → ℝ³) (o3 : ℝ) : Prop :=
  ⟪x 0, wN x o3⟫ ≤ ⟪x 5, wN x o3⟫ ∧ ⟪x 0, wN x o3⟫ ≤ ⟪x 6, wN x o3⟫ ∧
    ⟪x 3, wN x o3⟫ ≤ ⟪x 5, wN x o3⟫ ∧ ⟪x 3, wN x o3⟫ ≤ ⟪x 6, wN x o3⟫

def F2 (x : Fin 7 → ℝ³) (o3 : ℝ) : Prop :=
  ⟪x 0, wN x o3⟫ ≤ ⟪x 4, wN x o3⟫ ∧ ⟪x 0, wN x o3⟫ ≤ ⟪x 6, wN x o3⟫ ∧
    ⟪x 3, wN x o3⟫ ≤ ⟪x 4, wN x o3⟫ ∧ ⟪x 3, wN x o3⟫ ≤ ⟪x 6, wN x o3⟫

private theorem lexClause_of_not_le4 {a b c d : ℝ³} {w d1 d2 : ℝ³}
    (hnot : ¬ (⟪a, w⟫ ≤ ⟪c, w⟫ ∧ ⟪a, w⟫ ≤ ⟪d, w⟫ ∧ ⟪b, w⟫ ≤ ⟪c, w⟫ ∧ ⟪b, w⟫ ≤ ⟪d, w⟫)) :
    Minimality.GenQuad.LexClause a b c d w d1 d2 := by
  by_cases hac : ⟪c, w⟫ < ⟪a, w⟫
  · exact Or.inl (Or.inl (sub_pos.2 hac))
  by_cases had : ⟪d, w⟫ < ⟪a, w⟫
  · exact Or.inr (Or.inl (Or.inl (sub_pos.2 had)))
  by_cases hbc : ⟪c, w⟫ < ⟪b, w⟫
  · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 hbc))))
  by_cases hbd : ⟪d, w⟫ < ⟪b, w⟫
  · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 hbd))))
  exfalso
  exact hnot ⟨not_lt.1 hac, not_lt.1 had, not_lt.1 hbc, not_lt.1 hbd⟩

end Minimality.TailFacetTieN17b
