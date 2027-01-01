module

public import MinimalityExtra.TricappedInequalities.SixNumberPolynomials

/-!
# The certificate for the inequality in six numbers, part 1

Parts of a division of the unit cube. At each leaf all polynomials of one of the lists in `SixNumbers.lists` are positive.
-/

@[expose] public section

namespace SixNumbers

open KroneckerBoxCheck

set_option maxRecDepth 100000

/-- A part of the division. -/
def part1 : Tree4 :=
  (.N (.L 0) (.L 3))

theorem part1_check : part1.check lists .b ⟨⟨0, 0, 0, 0⟩, ⟨2, 1, 1, 1⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part2 : Tree4 :=
  (.N (.L 1) (.N (.N (.L 0) (.N (.L 1) (.N (.N (.N (.L 0) (.N (.L 1) (.N (.L 0) (.N (.L 0) (.L 1))))) (.L 1)) (.N (.N (.L 0) (.N (.L 1) (.N (.N (.L 0)
  (.L 1)) (.N (.L 0) (.L 1))))) (.L 1))))) (.L 1)))

theorem part2_check : part2.check lists .d ⟨⟨1, 0, 0, 0⟩, ⟨2, 2, 2, 1⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part3 : Tree4 :=
  (.N (.N (.L 0) (.N (.N (.L 1) (.N (.L 0) (.L 1))) (.L 0))) (.N (.L 0) (.N (.L 1) (.N (.L 1) (.N (.N (.L 0) (.N (.L 1) (.N (.L 0) (.N (.L 0) (.N (.L
      0)
  (.L 3)))))) (.N (.L 0) (.N (.L 1) (.N (.L 1) (.N (.N (.L 0) (.L 3)) (.L 2))))))))))

theorem part3_check : part3.check lists .a ⟨⟨1, 0, 1, 0⟩, ⟨2, 2, 2, 2⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part4 : Tree4 :=
  (.L 0)

theorem part4_check : part4.check lists .c ⟨⟨2, 0, 1, 1⟩, ⟨4, 4, 2, 2⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part5 : Tree4 :=
  (.N (.N (.L 0) (.N (.L 0) (.N (.N (.L 1) (.N (.N (.L 0) (.N (.L 1) (.L 3))) (.L 1))) (.N (.N (.L 0) (.N (.L 0) (.N (.L 1) (.L 0)))) (.N (.L 0) (.N
  (.L 0) (.N (.N (.L 1) (.N (.L 3) (.N (.L 0) (.L 3)))) (.L 3)))))))) (.N (.L 0) (.N (.L 0) (.N (.N (.N (.N (.L 0) (.N (.L 1) (.L 3))) (.N (.L 0) (.N
  (.L 1) (.N (.L 1) (.N (.N (.L 1) (.L 3)) (.L 1)))))) (.N (.N (.L 0) (.N (.L 1) (.L 3))) (.N (.L 1) (.N (.L 1) (.N (.N (.N (.L 1) (.L 3)) (.N (.L 1)
      (.N
  (.L 1) (.N (.L 1) (.N (.L 3) (.L 1)))))) (.N (.N (.L 1) (.L 3)) (.N (.L 1) (.N (.L 1) (.N (.N (.L 3) (.L 1)) (.N (.L 3) (.N (.L 1) (.L 3))))))))))))
  (.N (.N (.N (.L 0) (.L 3)) (.N (.L 0) (.N (.N (.N (.L 3) (.N (.L 1) (.L 3))) (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.L 3)))) (.L 3)))) (.N (.N (.L 0)
  (.L 3)) (.N (.L 0) (.N (.N (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.L 3))) (.N (.L 3) (.N (.N (.N (.N (.N (.L 0) (.L 3)) (.L 1)) (.N (.N (.L 0) (.L 3))
  (.L 1))) (.L 3)) (.L 3)))) (.L 3)))))))))

theorem part5_check : part5.check lists .d ⟨⟨2, 1, 2, 1⟩, ⟨4, 4, 4, 2⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part6 : Tree4 :=
  (.N (.N (.L 0) (.N (.L 0) (.N (.N (.L 0) (.N (.L 0) (.N (.L 0) (.L 3)))) (.L 3)))) (.N (.L 0) (.N (.L 0) (.N (.N (.N (.L 0) (.N (.L 0) (.L 3))) (.N
  (.L 3) (.N (.L 0) (.L 3)))) (.L 3)))))

theorem part6_check : part6.check lists .d ⟨⟨2, 1, 3, 1⟩, ⟨4, 4, 4, 2⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part7 : Tree4 :=
  (.L 0)

theorem part7_check : part7.check lists .c ⟨⟨3, 0, 1, 1⟩, ⟨4, 4, 2, 2⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part8 : Tree4 :=
  (.N (.N (.L 0) (.N (.L 1) (.N (.L 1) (.N (.N (.L 0) (.N (.L 1) (.N (.N (.N (.L 0) (.L 3)) (.N (.L 1) (.L 3))) (.N (.N (.L 0) (.L 3)) (.N (.L 1)
  (.L 3)))))) (.L 2))))) (.L 2))

theorem part8_check : part8.check lists .a ⟨⟨3, 1, 2, 2⟩, ⟨4, 4, 4, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part9 : Tree4 :=
  (.L 1)

theorem part9_check : part9.check lists .c ⟨⟨6, 2, 2, 3⟩, ⟨8, 8, 4, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part10 : Tree4 :=
  (.L 1)

theorem part10_check : part10.check lists .d ⟨⟨6, 3, 4, 3⟩, ⟨8, 8, 8, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part11 : Tree4 :=
  (.N (.N (.N (.L 1) (.L 0)) (.N (.N (.N (.N (.L 1) (.N (.L 1) (.L 3))) (.N (.L 1) (.N (.L 1) (.N (.L 1) (.N (.N (.L 1) (.L 3)) (.L 1)))))) (.N (.N
  (.L 1) (.N (.N (.L 1) (.N (.L 3) (.N (.L 1) (.L 3)))) (.L 3))) (.N (.L 1) (.N (.L 1) (.N (.N (.N (.L 1) (.L 3)) (.L 2)) (.N (.N (.L 2) (.L 3))
  (.L 2))))))) (.N (.N (.N (.N (.N (.L 1) (.N (.L 0) (.L 1))) (.L 3)) (.L 3)) (.N (.N (.L 1) (.N (.N (.N (.L 0) (.L 3)) (.L 2)) (.N (.N (.L 0) (.L 3))
  (.L 2)))) (.L 3))) (.N (.N (.N (.N (.N (.L 3) (.N (.L 0) (.L 3))) (.N (.L 3) (.N (.L 0) (.L 3)))) (.L 3)) (.L 3)) (.N (.N (.L 2) (.N (.N (.N (.L 0)
  (.L 3)) (.L 2)) (.N (.L 4) (.L 2)))) (.L 3)))))) (.L 2))

theorem part11_check : part11.check lists .a ⟨⟨6, 3, 5, 6⟩, ⟨8, 8, 8, 8⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part12 : Tree4 :=
  (.N (.L 1) (.N (.N (.L 0) (.L 2)) (.N (.L 0) (.L 2))))

theorem part12_check : part12.check lists .c ⟨⟨12, 6, 5, 7⟩, ⟨16, 16, 8, 8⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part13 : Tree4 :=
  (.N (.N (.N (.N (.L 1) (.N (.N (.N (.L 0) (.L 3)) (.N (.L 1) (.N (.L 1) (.L 3)))) (.N (.N (.L 1) (.L 3)) (.N (.L 1) (.N (.L 1) (.L 3)))))) (.N (.N
      (.N
  (.L 3) (.N (.L 1) (.L 3))) (.N (.L 3) (.N (.L 1) (.L 3)))) (.L 3))) (.N (.L 2) (.N (.L 2) (.N (.N (.N (.L 2) (.L 3)) (.L 2)) (.L 4))))) (.N (.N (.N
  (.L 1) (.N (.N (.N (.N (.L 1) (.N (.L 1) (.N (.L 0) (.L 1)))) (.L 3)) (.N (.L 1) (.N (.L 1) (.L 3)))) (.N (.N (.N (.L 1) (.N (.N (.L 0) (.L 1)) (.N
  (.L 3) (.N (.L 0) (.L 3))))) (.L 3)) (.N (.L 1) (.N (.N (.N (.N (.L 1) (.L 3)) (.L 1)) (.L 2)) (.L 3)))))) (.N (.N (.N (.L 3) (.N (.N (.L 1) (.N (.L
      1)
  (.L 4))) (.L 3))) (.N (.L 3) (.N (.N (.L 1) (.L 3)) (.L 3)))) (.L 3))) (.L 2)))

theorem part13_check : part13.check lists .d ⟨⟨12, 7, 10, 7⟩, ⟨16, 16, 16, 8⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part14 : Tree4 :=
  (.N (.N (.N (.N (.N (.N (.L 3) (.N (.N (.L 1) (.L 0)) (.L 3))) (.N (.L 3) (.N (.N (.N (.L 1) (.N (.N (.L 0) (.L 3)) (.L 1))) (.L 3)) (.L 3)))) (.L
      3))
  (.L 3)) (.N (.N (.L 2) (.L 4)) (.L 3))) (.N (.N (.N (.N (.N (.L 3) (.N (.N (.N (.N (.N (.L 0) (.L 3)) (.L 2)) (.N (.L 3) (.L 2))) (.L 3)) (.L 3)))
      (.N
  (.L 3) (.N (.N (.N (.N (.L 3) (.L 2)) (.L 4)) (.L 3)) (.L 3)))) (.L 3)) (.L 3)) (.N (.N (.L 2) (.L 4)) (.L 3))))

theorem part14_check : part14.check lists .d ⟨⟨12, 7, 11, 7⟩, ⟨16, 16, 16, 8⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part15 : Tree4 :=
  (.L 2)

theorem part15_check : part15.check lists .b ⟨⟨13, 3, 5, 7⟩, ⟨16, 8, 8, 8⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part16 : Tree4 :=
  (.L 2)

theorem part16_check : part16.check lists .b ⟨⟨7, 1, 2, 3⟩, ⟨8, 4, 4, 4⟩⟩ = true := by decide +kernel

/-- A part of the division. -/
def part17 : Tree4 :=
  (.N (.N (.N (.L 0) (.N (.N (.N (.N (.L 0) (.L 3)) (.N (.L 0) (.N (.L 2) (.L 3)))) (.N (.N (.L 0) (.L 3)) (.N (.L 0) (.N (.N (.N (.N (.L 2) (.L 3))
  (.L 2)) (.N (.L 4) (.L 2))) (.L 4))))) (.N (.N (.L 3) (.N (.L 0) (.L 3))) (.N (.L 3) (.N (.L 0) (.L 3)))))) (.N (.L 0) (.N (.N (.L 2) (.N (.N (.L 2)
  (.N (.L 2) (.L 4))) (.L 2))) (.N (.N (.N (.L 0) (.L 3)) (.N (.L 2) (.L 4))) (.N (.N (.N (.L 2) (.L 4)) (.L 4)) (.N (.L 2) (.L 4))))))) (.N (.N (.L
      0)
  (.N (.N (.N (.N (.L 0) (.L 3)) (.N (.N (.L 2) (.N (.N (.L 0) (.L 2)) (.N (.L 0) (.L 2)))) (.L 4))) (.N (.N (.N (.N (.L 0) (.N (.L 0) (.N (.L 0) (.N
      (.N
  (.L 0) (.N (.L 0) (.L 2))) (.L 0))))) (.L 0)) (.L 3)) (.N (.N (.L 2) (.N (.N (.N (.L 0) (.L 4)) (.L 2)) (.N (.N (.L 0) (.L 4)) (.L 2)))) (.L 4))))
  (.L 4))) (.N (.L 2) (.N (.N (.N (.N (.L 2) (.N (.L 2) (.L 4))) (.N (.L 2) (.N (.L 2) (.L 4)))) (.N (.N (.L 2) (.L 4)) (.N (.L 2) (.L 4)))) (.L
      4)))))

theorem part17_check : part17.check lists .d ⟨⟨3, 1, 3, 1⟩, ⟨4, 4, 4, 2⟩⟩ = true := by decide +kernel

end SixNumbers
