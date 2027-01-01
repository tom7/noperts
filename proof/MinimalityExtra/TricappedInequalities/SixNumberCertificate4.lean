module

public import MinimalityExtra.TricappedInequalities.SixNumberPolynomials

/-!
# The certificate for the inequality in six numbers, part 4

Parts of a division of the unit cube. At each leaf all polynomials of one of the lists in `SixNumbers.lists` are positive.
-/

@[expose] public section

namespace SixNumbers

open KroneckerBoxCheck

set_option maxRecDepth 100000

/-- A part of the division. -/
def part37 : Tree4 :=
  (.N (.N (.N (.N (.N (.N (.N (.L 1) (.L 3)) (.N (.L 1) (.L 3))) (.L 2)) (.N (.N (.L 1) (.L 3)) (.L 2))) (.L 4)) (.N (.N (.N (.L 3) (.L 2)) (.L 4))
  (.L 3))) (.N (.L 2) (.N (.L 2) (.L 4))))

theorem part37_check : part37.check lists .a ⟨⟨6, 6, 3, 7⟩, ⟨8, 8, 8, 8⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part38 : Tree4 :=
  (.N (.N (.N (.N (.N (.L 1) (.N (.N (.N (.L 1) (.N (.L 1) (.L 3))) (.L 1)) (.N (.N (.L 1) (.N (.L 1) (.L 3))) (.L 1)))) (.N (.L 1) (.N (.N (.L 3) (.N
  (.N (.L 1) (.N (.N (.L 3) (.L 2)) (.L 4))) (.N (.L 1) (.L 3)))) (.N (.L 3) (.N (.L 2) (.N (.L 1) (.L 3))))))) (.L 2)) (.N (.N (.L 1) (.N (.L 1) (.N
      (.N
  (.L 3) (.L 2)) (.L 1)))) (.L 2))) (.N (.N (.N (.N (.N (.N (.L 3) (.N (.N (.N (.N (.L 3) (.L 2)) (.L 4)) (.L 3)) (.L 3))) (.L 4)) (.L 3)) (.L 3)) (.N
  (.N (.N (.N (.N (.L 2) (.L 4)) (.L 2)) (.L 2)) (.L 4)) (.L 4))) (.L 4)))

theorem part38_check : part38.check lists .c ⟨⟨6, 7, 1, 3⟩, ⟨8, 8, 4, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part39 : Tree4 :=
  (.N (.L 2) (.N (.L 2) (.N (.N (.N (.N (.L 2) (.L 4)) (.N (.L 2) (.L 4))) (.N (.N (.L 2) (.L 4)) (.N (.L 2) (.L 4)))) (.N (.L 4) (.N (.N (.L 2) (.L
      4))
  (.L 4))))))

theorem part39_check : part39.check lists .b ⟨⟨7, 3, 1, 3⟩, ⟨8, 4, 4, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part40 : Tree4 :=
  (.N (.N (.N (.N (.L 3) (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.L 3)))) (.L 3)) (.L 3)) (.N (.N (.N (.L 1) (.N (.N (.N (.L 1) (.N (.L 1) (.N (.L 3) (.N
  (.L 1) (.L 4))))) (.N (.N (.L 1) (.N (.N (.L 1) (.L 3)) (.N (.L 1) (.N (.L 1) (.L 3))))) (.L 3))) (.N (.L 2) (.N (.L 2) (.L 4))))) (.L 4)) (.N (.N
      (.N
  (.L 3) (.N (.N (.L 1) (.L 3)) (.L 4))) (.N (.N (.N (.N (.L 3) (.L 4)) (.L 3)) (.L 3)) (.N (.N (.N (.N (.N (.L 1) (.L 4)) (.N (.L 2) (.L 4))) (.N (.N
  (.N (.L 2) (.L 4)) (.L 4)) (.N (.N (.L 2) (.L 4)) (.L 4)))) (.L 4)) (.L 4)))) (.L 4))))

theorem part40_check : part40.check lists .a ⟨⟨1, 1, 1, 0⟩, ⟨2, 2, 2, 2⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part41 : Tree4 :=
  (.N (.N (.N (.N (.L 3) (.N (.N (.N (.N (.L 3) (.N (.L 1) (.L 3))) (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.L 3)))) (.L 3)) (.L 3))) (.N (.L 3) (.N (.N
      (.N
  (.N (.L 3) (.N (.N (.N (.L 1) (.N (.L 3) (.L 1))) (.L 3)) (.L 3))) (.N (.L 3) (.N (.N (.N (.N (.L 3) (.L 1)) (.N (.L 3) (.L 1))) (.L 3)) (.L 3))))
  (.L 3)) (.L 3)))) (.L 3)) (.L 3))

theorem part41_check : part41.check lists .b ⟨⟨2, 1, 1, 1⟩, ⟨4, 2, 2, 2⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part42 : Tree4 :=
  (.N (.N (.N (.N (.L 1) (.N (.L 1) (.N (.L 1) (.N (.L 3) (.N (.L 1) (.L 3)))))) (.L 1)) (.N (.N (.N (.L 1) (.N (.L 1) (.N (.N (.L 1) (.L 3)) (.L
      1))))
  (.N (.N (.L 1) (.N (.N (.L 1) (.N (.L 1) (.L 3))) (.L 1))) (.N (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.L 3))) (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.L
      3))))))
  (.N (.L 1) (.N (.L 1) (.N (.L 2) (.N (.N (.L 2) (.L 4)) (.L 2))))))) (.N (.N (.L 3) (.N (.N (.L 1) (.L 4)) (.L 4))) (.N (.N (.N (.N (.N (.L 3) (.N
  (.L 1) (.L 3))) (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.L 3)))) (.L 3)) (.L 3)) (.N (.N (.L 2) (.L 4)) (.L 4)))))

theorem part42_check : part42.check lists .c ⟨⟨6, 4, 2, 2⟩, ⟨8, 8, 4, 4⟩⟩ = true := by decide +kernel

end SixNumbers
