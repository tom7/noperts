module

public import MinimalityExtra.TricappedInequalities.SixNumberPolynomials

/-!
# The certificate for the inequality in six numbers, part 2

Parts of a division of the unit cube. At each leaf all polynomials of one of the lists in `SixNumbers.lists` are positive.
-/

@[expose] public section

namespace SixNumbers

open KroneckerBoxCheck

set_option maxRecDepth 100000

/-- A part of the division. -/
def part18 : Tree4 :=
  (.N (.N (.N (.L 1) (.N (.L 1) (.N (.N (.L 1) (.L 3)) (.L 1)))) (.N (.L 1) (.N (.L 1) (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.N (.L 1) (.L 3))))))) (.N
  (.L 1) (.N (.L 1) (.N (.L 1) (.N (.N (.N (.L 1) (.N (.L 1) (.N (.N (.L 1) (.N (.L 1) (.L 3))) (.L 1)))) (.N (.L 1) (.N (.N (.L 3) (.L 1)) (.N (.N
      (.N
  (.L 1) (.L 3)) (.L 3)) (.N (.N (.L 1) (.L 4)) (.N (.N (.L 1) (.N (.N (.L 1) (.L 3)) (.L 1))) (.L 3))))))) (.N (.L 1) (.N (.L 1) (.N (.L 1) (.N (.N
  (.L 2) (.N (.L 1) (.L 4))) (.L 2))))))))))

theorem part18_check : part18.check lists .a ⟨⟨1, 1, 0, 0⟩, ⟨2, 2, 2, 2⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part19 : Tree4 :=
  (.N (.L 1) (.L 1))

theorem part19_check : part19.check lists .d ⟨⟨2, 2, 0, 1⟩, ⟨4, 4, 4, 2⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part20 : Tree4 :=
  (.N (.N (.N (.N (.L 1) (.N (.L 3) (.L 1))) (.L 3)) (.L 3)) (.N (.N (.L 1) (.N (.L 1) (.N (.N (.L 1) (.N (.L 1) (.L 3))) (.L 1)))) (.N (.L 1) (.N (.N
  (.L 3) (.N (.L 1) (.N (.L 1) (.L 3)))) (.N (.L 3) (.N (.N (.L 1) (.N (.L 1) (.N (.L 3) (.N (.L 1) (.L 3))))) (.N (.L 1) (.L 3))))))))

theorem part20_check : part20.check lists .a ⟨⟨2, 2, 1, 2⟩, ⟨4, 4, 4, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part21 : Tree4 :=
  (.N (.N (.N (.N (.N (.L 3) (.L 1)) (.N (.L 3) (.L 1))) (.L 3)) (.L 3)) (.N (.N (.L 1) (.N (.N (.N (.L 1) (.N (.L 1) (.L 3))) (.L 1)) (.N (.N (.L 1)
      (.N
  (.L 1) (.L 3))) (.L 1)))) (.N (.L 1) (.N (.N (.L 3) (.N (.N (.L 1) (.N (.N (.L 3) (.N (.L 1) (.L 3))) (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.L 3)))))
      (.N
  (.N (.N (.L 3) (.L 1)) (.N (.L 3) (.L 1))) (.L 3)))) (.N (.L 3) (.N (.N (.L 1) (.N (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.L 3))) (.L 3))) (.N (.N (.N
  (.L 3) (.L 1)) (.L 1)) (.L 3))))))))

theorem part21_check : part21.check lists .a ⟨⟨2, 2, 1, 3⟩, ⟨4, 4, 4, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part22 : Tree4 :=
  (.N (.N (.N (.N (.L 1) (.N (.L 1) (.N (.L 3) (.L 1)))) (.N (.L 1) (.L 3))) (.L 1)) (.N (.N (.N (.L 1) (.N (.N (.L 3) (.L 1)) (.L 1))) (.N (.L 1)
  (.L 3))) (.L 1)))

theorem part22_check : part22.check lists .d ⟨⟨2, 3, 0, 1⟩, ⟨4, 4, 4, 2⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part23 : Tree4 :=
  (.N (.N (.L 3) (.N (.N (.N (.L 1) (.N (.N (.N (.L 1) (.L 3)) (.L 3)) (.L 1))) (.N (.L 3) (.N (.L 3) (.N (.N (.N (.N (.L 3) (.N (.L 1) (.L 3))) (.N
  (.L 3) (.N (.N (.L 1) (.L 3)) (.L 3)))) (.L 3)) (.L 3))))) (.N (.N (.N (.L 3) (.N (.L 1) (.N (.L 1) (.L 3)))) (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.N
  (.L 1) (.L 3))))) (.L 3)))) (.N (.L 3) (.N (.N (.N (.N (.N (.N (.L 1) (.L 3)) (.L 3)) (.N (.L 1) (.N (.L 1) (.N (.L 1) (.L 1))))) (.N (.N (.L 1)
  (.L 3)) (.L 1))) (.L 3)) (.N (.N (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.N (.L 1) (.L 3)))) (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.N (.L 1) (.L 3)))))
  (.L 3)))))

theorem part23_check : part23.check lists .d ⟨⟨2, 3, 1, 1⟩, ⟨4, 4, 4, 2⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part24 : Tree4 :=
  (.L 1)

theorem part24_check : part24.check lists .d ⟨⟨3, 2, 0, 1⟩, ⟨4, 4, 4, 2⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part25 : Tree4 :=
  (.N (.N (.L 1) (.N (.L 1) (.N (.L 1) (.N (.N (.L 1) (.N (.L 1) (.N (.N (.N (.L 1) (.L 3)) (.N (.L 1) (.N (.L 1) (.N (.L 1) (.N (.L 3) (.N (.L 1)
  (.L 3))))))) (.N (.N (.N (.L 1) (.L 3)) (.L 3)) (.N (.N (.L 1) (.N (.L 1) (.N (.N (.L 1) (.L 3)) (.L 2)))) (.N (.L 1) (.N (.N (.L 3) (.N (.L 2)
  (.L 3))) (.L 4)))))))) (.L 2))))) (.L 2))

theorem part25_check : part25.check lists .a ⟨⟨3, 2, 1, 2⟩, ⟨4, 4, 4, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part26 : Tree4 :=
  (.N (.N (.L 1) (.N (.L 1) (.N (.N (.N (.N (.L 1) (.N (.N (.N (.L 1) (.N (.L 1) (.N (.N (.L 3) (.L 1)) (.N (.L 3) (.N (.L 1) (.L 3)))))) (.L 1)) (.N
      (.N
  (.L 1) (.N (.L 1) (.L 3))) (.N (.L 1) (.N (.L 1) (.N (.N (.N (.L 1) (.N (.L 1) (.L 3))) (.L 2)) (.L 2))))))) (.N (.L 1) (.N (.N (.N (.N (.L 1) (.L
      3))
  (.L 3)) (.N (.N (.L 1) (.N (.N (.N (.N (.L 1) (.L 3)) (.L 3)) (.L 2)) (.N (.N (.N (.L 1) (.L 3)) (.L 3)) (.L 2)))) (.N (.N (.N (.N (.L 1) (.N (.L 1)
  (.L 3))) (.L 1)) (.N (.N (.L 1) (.N (.L 1) (.L 3))) (.L 2))) (.L 4)))) (.N (.N (.N (.N (.L 1) (.N (.L 3) (.L 1))) (.L 3)) (.L 3)) (.N (.N (.L 1)
  (.L 4)) (.N (.N (.N (.N (.L 2) (.L 4)) (.L 2)) (.L 2)) (.L 3))))))) (.L 2)) (.N (.N (.N (.L 1) (.N (.N (.N (.L 1) (.N (.L 1) (.L 3))) (.L 2)) (.N
      (.N
  (.L 1) (.N (.L 1) (.L 3))) (.L 2)))) (.N (.L 1) (.N (.N (.N (.N (.N (.N (.L 3) (.L 1)) (.L 1)) (.L 3)) (.L 3)) (.N (.L 2) (.L 4))) (.L 4)))) (.L
      2)))))
  (.L 2))

theorem part26_check : part26.check lists .a ⟨⟨3, 2, 1, 3⟩, ⟨4, 4, 4, 4⟩⟩ = true := by decide +kernel

end SixNumbers
