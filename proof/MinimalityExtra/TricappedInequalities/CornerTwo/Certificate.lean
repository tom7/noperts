module

public import MinimalityExtra.TricappedInequalities.CornerTwo.Polynomials

/-!
# The certificate for the tests at the second corner

A division of the unit cube into 329 boxes. In each box all polynomials of one of the lists in `SecondCorner.lists` are positive.
-/

@[expose] public section

namespace SecondCorner

open KroneckerBoxCheck

set_option maxRecDepth 100000

/-- The division of the unit cube. -/
def tree : Tree4 :=
  (.N (.N (.N (.L 0) (.L 14)) (.N (.L 8) (.N (.N (.N (.L 8) (.L 9)) (.N (.L 8) (.L 2))) (.N (.N (.N (.N (.N (.L 8) (.L 9)) (.N (.L 8) (.L 9))) (.N
  (.L 12) (.N (.N (.L 8) (.N (.N (.L 8) (.L 10)) (.N (.L 8) (.L 10)))) (.N (.L 9) (.N (.L 12) (.N (.L 9) (.N (.N (.L 12) (.N (.L 9) (.N (.L 9) (.L
      5))))
  (.L 5)))))))) (.N (.N (.L 11) (.N (.L 9) (.N (.L 9) (.L 11)))) (.N (.L 6) (.N (.N (.N (.L 11) (.N (.N (.L 9) (.N (.L 5) (.N (.L 9) (.L 4)))) (.L
      4)))
  (.L 6)) (.L 6))))) (.N (.N (.N (.N (.L 8) (.L 3)) (.L 1)) (.N (.N (.N (.L 8) (.N (.N (.L 8) (.L 3)) (.L 1))) (.N (.L 2) (.N (.N (.L 2) (.N (.L 2)
      (.N
  (.N (.N (.L 2) (.N (.L 5) (.L 2))) (.L 5)) (.N (.L 2) (.N (.L 2) (.L 4)))))) (.L 2)))) (.L 1))) (.N (.N (.N (.L 2) (.N (.L 2) (.N (.N (.N (.L 2) (.N
  (.L 4) (.L 2))) (.L 4)) (.N (.L 2) (.N (.L 2) (.L 4)))))) (.L 2)) (.N (.N (.N (.N (.N (.N (.L 2) (.N (.N (.L 2) (.N (.L 2) (.L 4))) (.L 2))) (.N (.N
  (.N (.L 2) (.L 4)) (.L 2)) (.L 4))) (.N (.L 2) (.N (.L 2) (.N (.N (.L 2) (.L 4)) (.L 2))))) (.N (.N (.N (.N (.N (.N (.N (.L 4) (.L 2)) (.L 4)) (.L
      4))
  (.N (.L 2) (.L 4))) (.L 4)) (.L 6)) (.N (.N (.L 2) (.N (.L 4) (.N (.L 2) (.L 4)))) (.L 6)))) (.L 6)) (.N (.N (.L 2) (.N (.N (.N (.L 2) (.N (.N (.L
      2)
  (.L 4)) (.N (.L 1) (.L 4)))) (.N (.N (.L 4) (.N (.L 2) (.L 4))) (.L 6))) (.N (.L 2) (.N (.N (.N (.L 2) (.L 4)) (.N (.L 2) (.L 4))) (.L 6))))) (.N
      (.N
  (.N (.N (.L 2) (.L 4)) (.L 6)) (.N (.N (.L 2) (.N (.L 4) (.N (.L 2) (.L 4)))) (.L 6))) (.L 6)))))))))) (.N (.N (.L 0) (.L 13)) (.N (.N (.N (.N (.L
      0)
  (.N (.L 8) (.N (.L 0) (.N (.L 0) (.N (.L 8) (.N (.L 12) (.N (.L 0) (.N (.L 8) (.L 7))))))))) (.L 1)) (.N (.N (.L 0) (.N (.N (.L 0) (.N (.L 0) (.N
      (.N
  (.L 14) (.N (.L 0) (.L 7))) (.L 7)))) (.N (.L 0) (.N (.L 0) (.L 7))))) (.N (.L 0) (.N (.N (.N (.L 0) (.N (.N (.N (.L 1) (.L 7)) (.N (.L 1) (.N (.L
      1)
  (.L 7)))) (.N (.N (.L 0) (.L 7)) (.N (.L 1) (.L 7))))) (.N (.L 1) (.N (.N (.N (.L 1) (.N (.L 1) (.L 7))) (.L 1)) (.N (.N (.L 1) (.L 7)) (.N (.L 1)
  (.L 7)))))) (.N (.N (.L 0) (.L 7)) (.N (.L 0) (.L 7))))))) (.N (.N (.N (.N (.N (.L 14) (.N (.N (.N (.N (.L 8) (.L 12)) (.N (.L 8) (.N (.L 10) (.N
  (.L 12) (.N (.L 10) (.L 12)))))) (.N (.L 14) (.N (.N (.N (.N (.L 8) (.L 12)) (.N (.L 8) (.N (.L 8) (.N (.L 12) (.N (.L 8) (.L 12)))))) (.N (.L 12)
      (.N
  (.L 8) (.L 12)))) (.L 14)))) (.N (.N (.L 7) (.N (.N (.N (.L 5) (.N (.L 9) (.L 5))) (.L 7)) (.L 6))) (.L 7)))) (.L 14)) (.L 6)) (.N (.N (.N (.N (.N
      (.N
  (.N (.L 8) (.N (.L 3) (.N (.N (.L 3) (.N (.L 3) (.N (.L 5) (.L 3)))) (.L 3)))) (.L 1)) (.N (.N (.N (.N (.N (.L 1) (.N (.L 8) (.N (.N (.L 1) (.N (.N
      (.N
  (.L 1) (.L 3)) (.L 1)) (.N (.L 5) (.L 1)))) (.L 1)))) (.L 1)) (.N (.N (.L 1) (.N (.N (.N (.L 1) (.L 5)) (.L 1)) (.N (.L 5) (.L 1)))) (.L 1))) (.N
      (.N
  (.N (.L 3) (.L 5)) (.L 3)) (.N (.L 5) (.N (.L 1) (.L 5))))) (.N (.L 1) (.L 3)))) (.N (.N (.N (.N (.N (.N (.L 2) (.N (.L 2) (.L 5))) (.L 2)) (.N (.L
      5)
  (.N (.L 2) (.L 5)))) (.N (.N (.L 5) (.N (.N (.L 2) (.L 5)) (.L 4))) (.L 6))) (.N (.L 2) (.N (.N (.N (.L 2) (.L 4)) (.N (.L 2) (.N (.L 2) (.L 4))))
  (.L 7)))) (.N (.L 7) (.N (.N (.N (.L 5) (.N (.L 1) (.L 5))) (.L 7)) (.L 6))))) (.N (.L 1) (.N (.N (.N (.L 1) (.N (.L 2) (.N (.N (.L 2) (.L 6)) (.N
  (.L 2) (.L 6))))) (.N (.L 1) (.N (.L 1) (.N (.N (.L 1) (.L 6)) (.N (.L 1) (.N (.L 2) (.L 6))))))) (.N (.N (.N (.N (.N (.L 1) (.N (.L 1) (.L 5)))
  (.L 2)) (.N (.L 7) (.N (.L 1) (.L 6)))) (.L 6)) (.N (.N (.L 1) (.N (.N (.L 1) (.L 7)) (.N (.L 1) (.L 7)))) (.N (.N (.N (.N (.N (.L 4) (.N (.L 1)
  (.L 4))) (.L 6)) (.L 6)) (.N (.N (.N (.N (.L 1) (.L 6)) (.N (.L 1) (.L 6))) (.L 6)) (.L 6))) (.L 6))))))) (.N (.N (.N (.N (.N (.N (.N (.N (.L 1)
  (.L 5)) (.L 1)) (.N (.L 5) (.L 1))) (.L 7)) (.N (.L 1) (.L 7))) (.L 7)) (.L 6)) (.N (.N (.N (.N (.L 1) (.N (.L 1) (.L 7))) (.N (.L 1) (.N (.L 1) (.N
  (.L 7) (.N (.L 1) (.L 7)))))) (.N (.N (.N (.L 1) (.L 7)) (.L 7)) (.N (.N (.L 1) (.L 7)) (.L 7)))) (.L 7)))) (.N (.N (.L 6) (.N (.N (.N (.L 6) (.N
      (.N
  (.N (.L 6) (.N (.N (.L 1) (.L 4)) (.L 6))) (.L 6)) (.L 6))) (.L 6)) (.L 6))) (.L 6)))) (.L 7)))))

theorem tree_check : check3 lists tree .a Box.unit = true := by decide +kernel

end SecondCorner
