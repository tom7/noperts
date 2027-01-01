module

public import MinimalityExtra.OneWrongSignSeparatedView

/-!
# One numerical solid for the view next to an edge of the cap

The tip is the origin. The edges have the lengths `1, 2, 1` and are perpendicular. The products of the normals are
`(1, -7/48, 13/48)`, `(8/31, 1, 9/62)`, `(7/24, 1/36, 1)`, the normal of the face `3 4 5` has the products `(132, 36, 312)/353`, so this is the near side.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace OneWrongSignSeparatedView

open TipPiercing Below AcuteBase OneWrongSign TwoShears OneWrongSignNearTests

private noncomputable def exq : Fin 3 → Fin 3 → ℝ := ![![1/2, 3/4, 5/6], ![5/6, 1/4, 3/4], ![11/12, 2/3, 2/3]]

private noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 2, 0], !₂[0, 0, 1], !₂[1/2, 3/2, 5/6], !₂[5/6, 1/2, 3/4], !₂[11/12, 4/3, 2/3], !₂[0, 0, 0]]

private noncomputable def exG : Fin 3 → ℝ³ := ![!₂[1, -7/96, 13/48], !₂[8/31, 1/2, 9/62], !₂[7/24, 1/72, 1]]

set_option maxHeartbeats 2000000 in
-- seventy vertex-face comparisons
private theorem ex_normals : Normals ex exq exG where
  faces := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨!₂[-1, 0, 0], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[0, -1, 0], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[0, 0, -1], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[-7/6, 1/2, 1], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[1, -7/6, 1], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[1, 1/2, -7/8], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[1, -7/96, 13/48], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[8/31, 1/2, 9/62], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[7/24, 1/72, 1], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[132/353, 18/353, 312/353], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [ex, PiLp.inner_apply, Fin.sum_univ_three]
  coord a := by
    ext l
    fin_cases a <;> fin_cases l <;> norm_num [Q, P, ex, exq, Fin.sum_univ_three]
  below a b h := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | norm_num [exq]
  normal l := by
    intro a ha b
    fin_cases l <;> fin_cases ha <;> fin_cases b <;> norm_num [ex, exG, PiLp.inner_apply, Fin.sum_univ_three]
  one l := by
    fin_cases l <;> norm_num [P, ex, exG, PiLp.inner_apply, Fin.sum_univ_three]

/-- The view opens this solid. The shape test of `TiltedViewWithProductRowLocally` does not apply: its inequality is false. -/
example : IsLocallyRupert (Finset.univ.image ex) ∧ (1 - exq 0 1) * (1 - exq 1 0) < exq 0 0 * exq 1 1 := by
  refine ⟨?_, by norm_num [exq]⟩
  refine locally_of_three_heights (i := 0) (j := 1) (k := 2) ex_normals (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [P, Q, ex, exG, PiLp.inner_apply, Fin.sum_univ_three]

/-- All hypotheses of `ThreeAcuteAnglesOfNotLocally`, except that the solid is not locally Rupert, hold here too. -/
example : ⟪exG 0, P ex 1⟫ < 0 ∧ 0 < ⟪exG 0, P ex 2⟫ ∧ 0 < ⟪exG 1, P ex 0⟫ ∧ 0 < ⟪exG 1, P ex 2⟫ ∧ 0 < ⟪exG 2, P ex 0⟫ ∧ 0 < ⟪exG 2, P ex 1⟫ ∧
    ⟪!₂[(132 : ℝ)/353, 18/353, 312/353], P ex 1⟫ ≤ ⟪!₂[(132 : ℝ)/353, 18/353, 312/353], P ex 2⟫ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [P, ex, exG, PiLp.inner_apply, Fin.sum_univ_three]

end OneWrongSignSeparatedView

end MinimalityExtra
