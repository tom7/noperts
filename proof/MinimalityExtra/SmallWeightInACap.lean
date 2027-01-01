module

public import MinimalityExtra.FourComparisonsWithTheHub
public import MinimalityExtra
public import MinimalityExtra.TricappedInequalities.Statements1
public import MinimalityExtra.TricappedInequalities.Statements2

@[expose] public section

/-!
# A small weight in a cap on the base

Proof of `TricappedWithSmallWeightInCapLocally`, and the example of its statement.
-/

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.HubInFront

namespace Minimality.NineInequalities

theorem _root_.MinimalityExtra.tricappedWithSmallWeightInCapLocally : TricappedWithSmallWeightInCapLocally := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h23 h3 t4
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := Minimality.NextToAHubEdge.numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := Minimality.NextToAHubEdge.numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := Minimality.NextToAHubEdge.numbers F.T.rot c3
  exact isLocallyRupert_of_high_t hS F h12 h23 (h3.imp_right fun h => ⟨h.1, h.2.1, h.2.2.2⟩) (h3.imp_right fun h => h.2.2.1) t4

/-- The example of the statement. -/
noncomputable def exH : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[5 / 12, 5 / 24, -1 / 24], !₂[-20 / 19, 15 / 19, 4 / 19], !₂[4 / 5, -2 / 5, 1 / 5]]

theorem exH_solid : Solid exH := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], exH j⟫ = ⟪!₂[a, c, e], exH i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], exH j⟫ < ⟪!₂[a, c, e], exH i⟫)) →
      ∃ m, IsOuterNormal exH t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-1) (-5) ?_
  on_goal 2 => refine key _ 0 (-1) (-2) ?_
  on_goal 3 => refine key _ (-1) 0 (-10) ?_
  on_goal 4 => refine key _ (-1) 0 (-5) ?_
  on_goal 5 => refine key _ (-3) (-4) 0 ?_
  on_goal 6 => refine key _ (-1) (-2) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 1 1 (-9) ?_
  on_goal 9 => refine key _ 1 0 1 ?_
  on_goal 10 => refine key _ 0 1 1 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exH, inner3] <;> norm_num)

/-- The hypotheses of `TricappedWithSmallWeightInCapLocally` can be satisfied. -/
theorem exH_isLocallyRupert : IsLocallyRupert (univ.image exH) := by
  have c : IsCapWithNumbers exH 1 2 3 5 1 (3 / 4) (1 / 5) ∧ IsCapWithNumbers exH 2 1 3 6 1 2 (1 / 2) ∧ IsCapWithNumbers exH 3 1 2 4 (1 / 10) 1 (1 / 2) := by
    refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [exH]
  exact tricappedWithSmallWeightInCapLocally exH _ _ _ _ _ _ _ _ _ exH_solid c.1 c.2.1 c.2.2 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num)

end Minimality.NineInequalities
