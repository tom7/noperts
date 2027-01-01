module

public import MinimalityExtra.TricappedInequalities.SixNumberPolynomials

/-!
# The certificate for the inequality in six numbers, part 5

Parts of a division of the unit cube. At each leaf all polynomials of one of the lists in `SixNumbers.lists` are positive.
-/

@[expose] public section

namespace SixNumbers

open KroneckerBoxCheck

set_option maxRecDepth 100000

/-- A part of the division. -/
def part43 : Tree4 :=
  (.N (.N (.N (.N (.N (.N (.L 1) (.N (.L 3) (.L 1))) (.L 3)) (.L 3)) (.N (.N (.L 1) (.N (.N (.L 4) (.L 2)) (.L 4))) (.N (.N (.N (.N (.L 1) (.N (.L 1)
  (.L 3))) (.L 2)) (.N (.N (.N (.L 1) (.L 3)) (.L 4)) (.L 2))) (.L 4)))) (.N (.N (.N (.N (.N (.L 3) (.N (.L 1) (.N (.L 1) (.L 3)))) (.N (.L 3) (.N (.N
  (.L 1) (.N (.N (.L 3) (.L 2)) (.L 4))) (.N (.N (.N (.L 3) (.L 2)) (.N (.L 3) (.L 2))) (.L 3))))) (.L 3)) (.L 3)) (.N (.N (.L 2) (.L 4)) (.N (.N (.N
      (.N
  (.N (.L 2) (.L 3)) (.L 4)) (.L 2)) (.N (.L 4) (.N (.L 2) (.L 4)))) (.L 4))))) (.L 3))

theorem part43_check : part43.check lists .c ⟨⟨6, 5, 2, 2⟩, ⟨8, 8, 4, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part44 : Tree4 :=
  (.N (.N (.L 2) (.N (.N (.N (.L 2) (.L 4)) (.L 2)) (.N (.N (.L 2) (.L 4)) (.N (.L 2) (.L 4))))) (.N (.N (.N (.N (.L 2) (.N (.L 2) (.L 4))) (.L 2))
      (.N
  (.N (.L 2) (.N (.L 2) (.L 4))) (.N (.L 2) (.N (.L 2) (.L 4))))) (.L 4)))

theorem part44_check : part44.check lists .b ⟨⟨7, 2, 2, 2⟩, ⟨8, 4, 4, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part45 : Tree4 :=
  (.N (.N (.N (.L 1) (.N (.N (.N (.L 1) (.L 3)) (.N (.L 1) (.N (.L 1) (.N (.N (.L 3) (.L 2)) (.L 4))))) (.N (.N (.N (.L 1) (.L 3)) (.L 3)) (.N (.L 2)
      (.N
  (.L 2) (.L 4)))))) (.N (.N (.N (.N (.L 1) (.N (.L 1) (.L 3))) (.N (.L 1) (.N (.L 1) (.N (.N (.N (.L 1) (.L 3)) (.L 2)) (.N (.N (.N (.L 1) (.L 3))
  (.L 3)) (.L 2)))))) (.N (.N (.N (.L 1) (.N (.N (.L 3) (.L 1)) (.N (.L 3) (.N (.L 1) (.L 3))))) (.N (.N (.L 1) (.N (.L 3) (.L 1))) (.L 3))) (.N (.L
      1)
  (.N (.L 1) (.N (.N (.L 4) (.L 2)) (.L 4)))))) (.N (.N (.L 3) (.N (.N (.N (.N (.L 3) (.L 2)) (.N (.L 3) (.L 2))) (.L 3)) (.L 3))) (.L 4)))) (.N (.L
      2)
  (.N (.L 2) (.N (.N (.N (.L 2) (.L 4)) (.L 2)) (.N (.L 4) (.L 2))))))

theorem part45_check : part45.check lists .a ⟨⟨6, 4, 4, 6⟩, ⟨8, 8, 8, 8⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part46 : Tree4 :=
  (.N (.N (.N (.L 1) (.N (.N (.N (.N (.L 1) (.L 3)) (.L 3)) (.N (.L 2) (.N (.L 2) (.L 4)))) (.N (.N (.N (.L 1) (.L 3)) (.L 3)) (.L 2)))) (.N (.N (.N
      (.N
  (.N (.L 1) (.L 3)) (.N (.N (.N (.L 3) (.N (.L 1) (.L 3))) (.N (.L 3) (.N (.L 1) (.L 3)))) (.L 3))) (.N (.L 2) (.N (.L 1) (.L 4)))) (.N (.N (.N (.L
      1)
  (.L 3)) (.L 3)) (.L 2))) (.L 4))) (.L 2))

theorem part46_check : part46.check lists .a ⟨⟨6, 4, 4, 7⟩, ⟨8, 8, 8, 8⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part47 : Tree4 :=
  (.N (.N (.N (.N (.N (.N (.L 3) (.N (.N (.N (.N (.L 3) (.L 1)) (.N (.L 3) (.L 2))) (.L 3)) (.L 3))) (.L 4)) (.L 3)) (.L 3)) (.N (.N (.N (.N (.N (.L
      2)
  (.L 4)) (.L 2)) (.N (.N (.L 2) (.L 4)) (.L 2))) (.L 4)) (.L 4))) (.N (.L 4) (.N (.N (.N (.N (.L 4) (.L 2)) (.L 2)) (.L 4)) (.L 4))))

theorem part47_check : part47.check lists .d ⟨⟨6, 4, 5, 3⟩, ⟨8, 8, 8, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part48 : Tree4 :=
  (.N (.N (.N (.N (.N (.N (.N (.L 3) (.N (.N (.N (.N (.N (.L 1) (.N (.L 1) (.L 3))) (.L 1)) (.N (.N (.L 1) (.N (.L 1) (.L 3))) (.L 2))) (.L 4)) (.N
      (.N
  (.N (.L 3) (.L 2)) (.L 4)) (.L 3)))) (.N (.L 3) (.N (.N (.N (.N (.N (.L 2) (.L 3)) (.L 2)) (.N (.N (.L 2) (.L 3)) (.L 2))) (.L 3)) (.L 4)))) (.L 3))
  (.L 3)) (.N (.N (.L 2) (.L 4)) (.L 4))) (.N (.L 4) (.N (.N (.L 2) (.L 4)) (.L 4)))) (.L 3))

theorem part48_check : part48.check lists .c ⟨⟨6, 5, 2, 3⟩, ⟨8, 8, 4, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part49 : Tree4 :=
  (.N (.N (.L 2) (.N (.N (.N (.N (.L 2) (.L 4)) (.L 4)) (.N (.L 2) (.L 4))) (.N (.N (.N (.L 2) (.L 4)) (.L 4)) (.N (.L 2) (.L 4))))) (.N (.N (.N (.N
  (.L 2) (.N (.L 2) (.L 4))) (.N (.L 2) (.N (.L 2) (.L 4)))) (.N (.N (.L 2) (.L 4)) (.N (.L 2) (.L 4)))) (.L 4)))

theorem part49_check : part49.check lists .b ⟨⟨7, 2, 2, 3⟩, ⟨8, 4, 4, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part50 : Tree4 :=
  (.L 4)

theorem part50_check : part50.check lists .d ⟨⟨3, 2, 3, 1⟩, ⟨4, 4, 4, 2⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part51 : Tree4 :=
  (.N (.N (.N (.L 4) (.N (.N (.N (.N (.N (.N (.N (.L 2) (.L 4)) (.L 4)) (.L 4)) (.N (.N (.L 2) (.L 4)) (.L 4))) (.N (.L 4) (.N (.N (.N (.L 2) (.L 4))
  (.L 4)) (.L 4)))) (.L 4)) (.L 4))) (.L 4)) (.L 4))

theorem part51_check : part51.check lists .c ⟨⟨3, 3, 1, 1⟩, ⟨4, 4, 2, 2⟩⟩ = true := by decide +kernel

end SixNumbers
