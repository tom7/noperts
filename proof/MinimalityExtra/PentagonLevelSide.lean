module

public import MinimalityExtra.ShadowLevelChord
public import MinimalityExtra.TricappedInequalities.Statements1

/-!
# A pentagon with a level side

The shadow of seven points is a pentagon with the side `ab`, and `a` and `b` have the same height. No corner of the pentagon is on the other side of
this level, and the feet of the corners on the line `ab` are in the same order as the corners. This is the case of `ShadowWithLevelChordLocally`
where one chain has no other corners.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

theorem pentagonWithLevelSideLocally : PentagonWithLevelSideLocally := by
  intro x u r h hl hh hX
  have X : ∀ i, i ≠ 0 → ⟪x (r 1) - x (r 0), x (r (i + 1))⟫ < ⟪x (r 1) - x (r 0), x (r i)⟫ := fun i hi => by
    have := hX i hi; rw [inner_sub_right] at this; linarith
  have a1 : _ < _ := X 1 (by decide)
  have a2 : _ < _ := X 2 (by decide)
  have a3 : _ < _ := X 3 (by decide)
  have a4 : _ < _ := X 4 (by decide)
  have hr : Function.Injective r := fun i j e => by
    have := congrArg (fun l => ⟪x (r 1) - x (r 0), x l⟫) e
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at this a1 a2 a3 a4; linarith)
  have z : ∀ i : Fin 5, i < 1 → i = 0 := by decide
  refine shadowWithLevelChordLocally 7 2 x u r 1 hr h hl (fun i hi => ?_) (fun i hi => hX i (Fin.pos_iff_ne_zero.1 (lt_of_lt_of_le (by decide) hi))) ?_
  · obtain rfl := z i hi
    exact real_inner_self_pos.2 fun e => by simpa [e] using hX 1 (by decide)
  · rcases hh with hh | hh
    · exact .inr ⟨fun i hi => by rw [z i hi, sub_self, inner_zero_right], fun i _ => hh i⟩
    · exact .inl ⟨fun i hi => by rw [z i hi, sub_self, inner_zero_right], fun i _ => hh i⟩

theorem tricappedNopertsHaveAWideAngleAtASide : TricappedNopertsHaveAWideAngleAtASide := by
  intro x u hL h1 h2 h hh f6 f5
  by_contra hc
  push Not at hc
  have ang : ∀ a b c : ℝ³, EuclideanGeometry.angle a b c < Real.pi / 2 → 0 < ⟪a - b, c - b⟫ := fun a b c h0 => by
    by_contra hn; push Not at hn
    refine absurd h0 (not_lt.2 ?_)
    rw [EuclideanGeometry.angle, InnerProductGeometry.angle, Real.pi_div_two_le_arccos]
    exact div_nonpos_of_nonpos_of_nonneg hn (by positivity)
  have a1 := ang _ _ _ hc.1
  have a2 := ang _ _ _ hc.2
  refine hL (pentagonWithLevelSideLocally x u _ h ?_ ?_ ?_)
  · change ⟪u, x 2 - x 1⟫ = 0
    simp only [inner_sub_right] at *; linarith
  · rcases mul_nonneg_iff.1 hh with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · left; intro i
      fin_cases i <;> simp only [inner_sub_right] at * <;> simp <;> linarith
    · right; intro i
      fin_cases i <;> simp only [inner_sub_right] at * <;> simp <;> linarith
  · intro i i0
    change ⟪x 2 - x 1, _⟫ < 0
    fin_cases i
    · exact absurd rfl i0
    · change ⟪x 2 - x 1, x 5 - x 2⟫ < 0
      rw [← neg_sub (x 1) (x 2), inner_neg_left]; linarith
    · change ⟪x 2 - x 1, x 0 - x 5⟫ < 0
      rw [← neg_sub (x 5) (x 0), inner_neg_right]; linarith
    · change ⟪x 2 - x 1, x 6 - x 0⟫ < 0
      rw [← neg_sub (x 0) (x 6), inner_neg_right]; linarith
    · change ⟪x 2 - x 1, x 1 - x 6⟫ < 0
      rw [← neg_sub (x 6) (x 1), inner_neg_right]; linarith

end MinimalityExtra
