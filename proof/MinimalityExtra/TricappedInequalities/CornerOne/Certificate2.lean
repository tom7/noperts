module

public import MinimalityExtra.TricappedInequalities.CornerOne.Polynomials

/-!
# The corner `1` above the cap `5`: the polynomials for `Fz < 0`

Divisions of the unit cube in the charts. At each leaf one of the listed polynomials is not negative.
-/

@[expose] public section

namespace MinimalityExtra.TricappedCornerOne

open KroneckerFiveBox

set_option maxRecDepth 100000

theorem cY2_1 : Tree.check (nums t₁ σ₁ [wallX, eF, tY2])
    (.N .a (.L 1) (.N .b (.L 2) (.L 1))) W₁ = true := by decide +kernel

theorem cY2_2 : Tree.check (nums t₂ σ₂ [eF, tY2])
    (.N .a (.N .b (.L 0) (.L 0)) (.L 0)) W₀ = true := by decide +kernel

theorem cY2_3 : Tree.check (nums t₁ σ₃ [tY2])
    (.L 0) W₂ = true := by decide +kernel

theorem cZ3_1 : Tree.check (nums t₁ σ₁ [wallX, eF, tZ3])
    (.N .a (.L 1) (.L 2)) W₁ = true := by decide +kernel

theorem cZ3_2 : Tree.check (nums t₂ σ₂ [eF, tZ3])
    (.N .a (.N .b (.L 0) (.L 0)) (.L 0)) W₀ = true := by decide +kernel

theorem cZ3_3 : Tree.check (nums t₁ σ₃ [wallX, wallQ, eF, tZ3])
    (.N .a (.N .b (.L 3) (.N .c (.L 2) (.N .d (.L 2) (.N .e (.N .a (.L 2) (.L 1)) (.L 3))))) (.N .b (.L 3) (.L 1))) W₂ = true := by decide +kernel

theorem cZ4_1 : Tree.check (nums t₁ σ₁ [tZ4])
    (.L 0) W₁ = true := by decide +kernel

theorem cZ4_2 : Tree.check (nums t₂ σ₂ [eF, tZ4])
    (.N .a (.N .b (.L 0) (.L 0)) (.L 0)) W₀ = true := by decide +kernel

theorem cZ4_3 : Tree.check (nums t₁ σ₃ [tZ4])
    (.L 0) W₂ = true := by decide +kernel

theorem cT0_1 : Tree.check (nums t₁ σ₁ [wallX, eF, tT0])
    (.N .a (.L 1) (.N .b (.L 2) (.L 1))) W₁ = true := by decide +kernel

theorem cT0_2 : Tree.check (nums t₂ σ₂ [eF, tT0])
    (.N .a (.N .b (.L 0) (.L 0)) (.L 0)) W₀ = true := by decide +kernel

theorem cT0_3 : Tree.check (nums t₁ σ₃ [tT0])
    (.L 0) W₂ = true := by decide +kernel

theorem cT5_1 : Tree.check (nums t₁ σ₁ [wallX, eF, tT5])
    (.N .a (.L 1) (.L 2)) W₁ = true := by decide +kernel

theorem cT5_2 : Tree.check (nums t₂ σ₂ [eF, tT5])
    (.N .a (.N .b (.L 0) (.L 0)) (.L 0)) W₀ = true := by decide +kernel

theorem cT5_3 : Tree.check (nums t₁ σ₃ [tT5])
    (.L 0) W₂ = true := by decide +kernel

end MinimalityExtra.TricappedCornerOne
