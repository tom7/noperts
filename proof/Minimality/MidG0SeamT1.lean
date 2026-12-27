module

public import Minimality.MidAssembly
public import Minimality.Type24ViewGen
public import Minimality.Type24SAT.K24.Wire24

@[expose] public section

set_option autoImplicit false

namespace Minimality.MidG0SeamT1

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.MidAssembly

section
variable {x : Fin 7 → ℝ³}

/-- Orientation of the facet `C = 025`: some sign `ε` makes `ε * Ar_C(0,2,5)` positive. -/
theorem orientC (F : S0xFac 9 s0x_S24 x) : ∃ ε : ℝ, 0 < ε * Ar F 2 0 5 2 := by
  have sw : Ar F 2 0 5 2 = -Ar F 2 0 2 5 := by ar_eq
  rcases (chi24_ne F).lt_or_gt with h | h
  · exact ⟨-1, by have := (ori24_aux F h).2.2.1; rw [sw]; linarith⟩
  · -- mirror chain
    have c0 : 0 < (-1 : ℝ) * Ar F 0 0 1 2 := by
      have i := brk_id24 F 0 0 1 2 6 (by decide) (by decide) (by decide)
      have f := off24 F 0 0 6 (by decide) (by decide)
      have n := nn24 F 0
      have hh : 0 < det3 (x 1 - x 0) (x 2 - x 0) (x 6 - x 0) := h
      have : Ar F 0 0 1 2 * ⟪F.N 0, x 0 - x 6⟫ < 0 := by rw [i]; nlinarith
      have : Ar F 0 0 1 2 < 0 := by
        by_contra hc; push Not at hc; nlinarith
      linarith
    exact step24 F 0 2 0 2 1 5 0 1 2 0 2 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (-1) (-1) (-1) (1) (1) c0 (by ar_eq) (by ar_eq) (by norm_num) (by norm_num) |> fun h2 => ⟨1, by rw [sw]; linarith⟩

end

end Minimality.MidG0SeamT1
