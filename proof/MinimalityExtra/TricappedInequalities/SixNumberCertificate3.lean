module

public import MinimalityExtra.TricappedInequalities.SixNumberPolynomials

/-!
# The certificate for the inequality in six numbers, part 3

Parts of a division of the unit cube. At each leaf all polynomials of one of the lists in `SixNumbers.lists` are positive.
-/

@[expose] public section

namespace SixNumbers

open KroneckerBoxCheck

set_option maxRecDepth 100000

/-- A part of the division. -/
def part27 : Tree4 :=
  (.L 1)

theorem part27_check : part27.check lists .d ⟨⟨3, 3, 0, 1⟩, ⟨4, 4, 4, 2⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part28 : Tree4 :=
  (.L 1)

theorem part28_check : part28.check lists .d ⟨⟨6, 6, 2, 2⟩, ⟨8, 8, 8, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part29 : Tree4 :=
  (.N (.N (.N (.L 1) (.N (.N (.L 3) (.L 1)) (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.L 3))))) (.N (.N (.L 1) (.N (.N (.L 1) (.L 3)) (.N (.L 1) (.N (.L 1)
  (.L 3))))) (.L 3))) (.N (.N (.L 1) (.N (.L 1) (.N (.N (.L 1) (.N (.L 1) (.L 4))) (.L 2)))) (.N (.L 1) (.N (.N (.N (.N (.L 1) (.L 3)) (.L 3)) (.L 2))
  (.N (.N (.N (.L 2) (.L 3)) (.L 4)) (.N (.L 2) (.L 4)))))))

theorem part29_check : part29.check lists .a ⟨⟨6, 6, 3, 4⟩, ⟨8, 8, 8, 8⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part30 : Tree4 :=
  (.N (.N (.N (.N (.L 1) (.N (.N (.L 1) (.N (.L 1) (.L 3))) (.N (.L 1) (.N (.L 1) (.N (.L 1) (.N (.N (.L 1) (.N (.L 1) (.L 3))) (.L 1))))))) (.N (.N
  (.L 3) (.N (.N (.L 1) (.L 3)) (.L 3))) (.N (.L 3) (.N (.N (.N (.N (.L 3) (.L 2)) (.N (.L 3) (.L 2))) (.L 3)) (.L 3))))) (.N (.N (.N (.N (.N (.L 1)
  (.L 3)) (.L 3)) (.N (.N (.L 1) (.N (.L 1) (.N (.L 3) (.N (.L 1) (.N (.L 1) (.L 3)))))) (.N (.L 1) (.L 3)))) (.N (.N (.N (.L 1) (.L 3)) (.L 3)) (.N
      (.N
  (.L 1) (.N (.N (.L 3) (.N (.L 1) (.N (.L 1) (.L 3)))) (.N (.L 3) (.L 2)))) (.N (.N (.L 1) (.N (.N (.L 1) (.L 3)) (.L 1))) (.L 3))))) (.L 3))) (.N
      (.N
  (.L 1) (.N (.N (.N (.L 2) (.N (.L 2) (.L 4))) (.L 2)) (.N (.N (.L 2) (.N (.L 2) (.L 4))) (.L 2)))) (.N (.L 2) (.N (.N (.L 4) (.N (.L 2) (.L 4)))
  (.L 4)))))

theorem part30_check : part30.check lists .a ⟨⟨6, 6, 3, 5⟩, ⟨8, 8, 8, 8⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part31 : Tree4 :=
  (.N (.N (.N (.L 1) (.N (.L 1) (.N (.L 1) (.N (.N (.L 1) (.L 3)) (.L 1))))) (.L 1)) (.N (.N (.N (.L 1) (.N (.L 1) (.N (.N (.L 1) (.N (.L 1) (.L 3)))
  (.L 1)))) (.N (.L 1) (.N (.N (.N (.N (.L 1) (.L 3)) (.L 3)) (.N (.L 1) (.N (.L 1) (.L 3)))) (.N (.N (.N (.L 1) (.L 3)) (.L 3)) (.N (.N (.L 1) (.N
      (.N
  (.L 3) (.L 2)) (.N (.L 3) (.L 2)))) (.N (.L 1) (.L 3))))))) (.L 2)))

theorem part31_check : part31.check lists .d ⟨⟨6, 7, 2, 2⟩, ⟨8, 8, 8, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part32 : Tree4 :=
  (.N (.N (.N (.N (.N (.L 3) (.N (.L 1) (.L 3))) (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.L 3)))) (.L 3)) (.L 3)) (.N (.N (.N (.N (.N (.L 1) (.N (.L 1)
  (.L 3))) (.L 1)) (.N (.N (.L 2) (.N (.L 1) (.L 4))) (.L 2))) (.L 4)) (.N (.N (.N (.N (.N (.L 1) (.L 3)) (.L 3)) (.L 2)) (.N (.N (.N (.L 2) (.L 3))
  (.L 4)) (.N (.L 2) (.N (.L 2) (.L 4))))) (.L 3))))

theorem part32_check : part32.check lists .a ⟨⟨6, 7, 3, 4⟩, ⟨8, 8, 8, 8⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part33 : Tree4 :=
  (.N (.N (.N (.N (.N (.L 3) (.N (.N (.N (.L 1) (.N (.L 3) (.L 1))) (.L 3)) (.L 3))) (.N (.L 3) (.N (.N (.N (.N (.L 3) (.N (.L 1) (.N (.L 1) (.L 3))))
  (.N (.L 3) (.L 2))) (.L 3)) (.L 3)))) (.L 3)) (.L 3)) (.N (.N (.N (.N (.N (.N (.L 1) (.L 4)) (.N (.L 2) (.L 4))) (.L 2)) (.N (.N (.N (.L 2) (.L 4))
      (.N
  (.L 2) (.L 4))) (.L 2))) (.L 4)) (.N (.N (.N (.L 4) (.N (.L 2) (.L 4))) (.N (.L 4) (.N (.L 2) (.L 4)))) (.L 3))))

theorem part33_check : part33.check lists .a ⟨⟨6, 7, 3, 5⟩, ⟨8, 8, 8, 8⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part34 : Tree4 :=
  (.N (.L 2) (.N (.L 2) (.N (.N (.N (.N (.L 2) (.N (.N (.L 4) (.L 2)) (.L 4))) (.N (.L 2) (.L 4))) (.N (.L 2) (.N (.L 2) (.L 4)))) (.N (.N (.N (.L 2)
  (.L 4)) (.N (.L 2) (.L 4))) (.N (.N (.L 2) (.N (.N (.L 4) (.L 2)) (.L 4))) (.N (.L 2) (.L 4)))))))

theorem part34_check : part34.check lists .b ⟨⟨7, 3, 1, 2⟩, ⟨8, 4, 4, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part35 : Tree4 :=
  (.L 1)

theorem part35_check : part35.check lists .d ⟨⟨6, 6, 2, 3⟩, ⟨8, 8, 8, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part36 : Tree4 :=
  (.N (.N (.N (.N (.N (.N (.N (.L 1) (.N (.L 1) (.N (.L 3) (.L 1)))) (.N (.L 1) (.L 3))) (.N (.L 1) (.N (.L 1) (.N (.N (.N (.L 1) (.N (.L 1) (.L 3)))
  (.L 2)) (.N (.N (.N (.L 1) (.L 3)) (.L 3)) (.L 2)))))) (.N (.N (.N (.L 1) (.N (.N (.L 3) (.L 1)) (.L 3))) (.N (.L 1) (.L 3))) (.N (.L 1) (.N (.L 1)
      (.N
  (.N (.N (.L 2) (.L 3)) (.L 2)) (.L 2)))))) (.N (.N (.L 3) (.N (.N (.N (.N (.L 3) (.L 2)) (.L 4)) (.L 3)) (.L 3))) (.L 4))) (.N (.N (.N (.N (.N (.L
      1)
  (.L 3)) (.L 3)) (.N (.N (.L 1) (.N (.N (.L 3) (.L 2)) (.L 4))) (.N (.N (.N (.N (.L 1) (.L 3)) (.L 2)) (.N (.N (.L 1) (.L 3)) (.L 2))) (.L 3)))) (.N
  (.L 3) (.N (.N (.L 1) (.L 4)) (.N (.L 2) (.L 3))))) (.L 3))) (.N (.N (.L 2) (.N (.N (.N (.L 2) (.L 4)) (.L 2)) (.N (.L 4) (.L 2)))) (.N (.L 2)
  (.L 4))))

theorem part36_check : part36.check lists .a ⟨⟨6, 6, 3, 6⟩, ⟨8, 8, 8, 8⟩⟩ = true := by decide +kernel

end SixNumbers
