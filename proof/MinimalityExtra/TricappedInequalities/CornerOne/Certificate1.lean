module

public import MinimalityExtra.TricappedInequalities.CornerOne.Polynomials

/-!
# The corner `1` above the cap `5`: the polynomials for both cases

Divisions of the unit cube in the charts. At each leaf one of the listed polynomials is not negative.
-/

@[expose] public section

namespace MinimalityExtra.TricappedCornerOne

open KroneckerFiveBox

set_option maxRecDepth 100000

theorem cl1_1 : Tree.check (nums t₁ σ₁ [eU])
    (.L 0) W₁ = true := by decide +kernel

theorem cl1_2 : Tree.check (nums t₂ σ₂ [wallG, eU])
    (.N .a (.N .b (.L 1) (.L 1)) (.L 1)) W₀ = true := by decide +kernel

theorem cl1_3 : Tree.check (nums t₁ σ₃ [eU])
    (.L 0) W₂ = true := by decide +kernel

theorem cph5_1 : Tree.check (nums t₁ σ₁ [wallX, tPh5])
    (.N .a (.L 1) (.N .b (.N .c (.L 1) (.N .d (.L 1) (.N .e (.L 1) (.N .a (.L 1) (.N .b (.N .c (.N .d (.L 1) (.N .e (.L 1) (.N .a (.L 1) (.N .b (.N .c
      (.N .d (.L 1) (.N .e (.L 1) (.N .a (.L 1) (.N .b (.N .c (.L 1) (.L 0)) (.L 1))))) (.L 0)) (.L 1))))) (.N .d (.L 0) (.N .e (.L 0) (.N .a (.N .b
      (.L 0) (.L 1)) (.L 0))))) (.L 1)))))) (.L 1))) W₁ = true := by decide +kernel

theorem cph5_2 : Tree.check (nums t₂ σ₂ [wallG, tPh5])
    (.N .a (.N .b (.L 1) (.L 1)) (.L 1)) W₀ = true := by decide +kernel

theorem cph5_3 : Tree.check (nums t₁ σ₃ [tPh5])
    (.L 0) W₂ = true := by decide +kernel

theorem cco_1 : Tree.check (nums t₁ σ₁ [wallX, wallG, tCo])
    (.N .a (.N .b (.L 2) (.N .c (.L 2) (.L 1))) (.N .b (.L 2) (.N .c (.L 2) (.N .d (.L 2) (.N .e (.N .a (.N .b (.L 2) (.N .c (.L 2) (.L 1))) (.L 2))
      (.L 2)))))) W₁ = true := by decide +kernel

theorem cco_2 : Tree.check (nums t₂ σ₂ [wallG, tCo])
    (.N .a (.N .b (.L 1) (.N .c (.L 1) (.N .d (.N .e (.N .a (.N .b (.L 1) (.N .c (.L 1) (.L 0))) (.L 1)) (.N .a (.N .b (.L 1) (.N .c (.L 1) (.N .d (.N
      .e (.L 0) (.N .a (.L 0) (.L 1))) (.L 0)))) (.L 1))) (.N .e (.N .a (.N .b (.N .c (.L 1) (.N .d (.N .e (.L 0) (.N .a (.L 0) (.L 1))) (.N .e (.L 0)
      (.N .a (.L 0) (.L 1))))) (.N .c (.N .d (.L 1) (.N .e (.L 0) (.N .a (.L 0) (.L 1)))) (.L 0))) (.L 1)) (.N .a (.N .b (.N .c (.L 1) (.N .d (.N .e
      (.N .a (.L 0) (.L 1)) (.N .a (.N .b (.L 1) (.L 0)) (.L 1))) (.N .e (.N .a (.L 0) (.L 1)) (.N .a (.N .b (.N .c (.L 1) (.L 0)) (.L 0)) (.L 1)))))
      (.N .c (.N .d (.L 1) (.N .e (.N .a (.L 0) (.L 1)) (.N .a (.L 0) (.L 1)))) (.L 0))) (.L 1)))))) (.L 1)) W₀ = true := by decide +kernel

theorem cco_3 : Tree.check (nums t₁ σ₃ [tCo])
    (.L 0) W₂ = true := by decide +kernel

theorem cG0_1 : Tree.check (nums t₁ σ₁ [tG0])
    (.L 0) W₁ = true := by decide +kernel

theorem cG0_2 : Tree.check (nums t₂ σ₂ [tG0])
    (.L 0) W₀ = true := by decide +kernel

theorem cG0_3 : Tree.check (nums t₁ σ₃ [tG0])
    (.L 0) W₃ = true := by decide +kernel

theorem cG0_5 : Tree.check (nums t₅ σ₅ [tG0])
    (.L 0) W₄ = true := by decide +kernel

theorem cG1_1 : Tree.check (nums t₁ σ₁ [tG1])
    (.L 0) W₁ = true := by decide +kernel

theorem cG1_2 : Tree.check (nums t₂ σ₂ [tG1])
    (.N .a (.N .b (.L 0) (.L 0)) (.L 0)) W₀ = true := by decide +kernel

theorem cG1_1b : Tree.check (nums t₁ σ₁ [wallX, tG1])
    (.N .a (.N .b (.N .c (.L 1) (.N .d (.L 1) (.N .e (.L 1) (.N .a (.N .b (.N .c (.N .d (.L 1) (.N .e (.L 1) (.N .a (.L 1) (.L 0)))) (.L 0)) (.L 1))
      (.L 0))))) (.L 1)) (.N .b (.N .c (.L 1) (.L 0)) (.L 1))) W₂ = true := by decide +kernel

end MinimalityExtra.TricappedCornerOne
