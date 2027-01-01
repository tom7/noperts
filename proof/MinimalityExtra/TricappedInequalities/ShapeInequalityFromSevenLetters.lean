module

public import MinimalityExtra.TricappedInequalities.ShapeInequalityReduction
public import MinimalityExtra.TricappedInequalities.FiveLettersCover

/-!
# `ShapeInequality` follows from `SevenLetters`
-/

@[expose] public section

namespace MinimalityExtra.TricappedShapeInequality

theorem fiveLetters : FiveLetters := fun _ _ _ _ _ hs hr hq he hc h0 h1 h2 h3 h4 h5 h6 =>
  FiveLettersCover.no_solution hs hr hq he hc h0 h1 h2 h3 h4 h5 h6

/-- `F₂ > 0` in the whole region. -/
theorem F2_pos_of_rows {n : Num} (R : n.Region) {X E : ℝ} (E0 : 0 ≤ E) (O : n.Rows X E) : 0 < n.F2 X E := F2_pos fiveLetters R E0 O

/-- **The statement about eight numbers follows from the statement about seven letters.** -/
theorem shapeInequality_of_sevenLetters (h7 : SevenLetters) : ShapeInequality := shapeInequality_of_letters h7 fiveLetters

end MinimalityExtra.TricappedShapeInequality
