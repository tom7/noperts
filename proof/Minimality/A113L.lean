module

public import Minimality.A101
public import Minimality.A113b
public import Minimality.A113f

@[expose] public section

set_option autoImplicit false

namespace Minimality.A113L

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83 Minimality.A101

/-- the two claims of `A101.ResRefl7` still open after A113 (claims 3 and 4) -/
def ResRefl8 : Prop :=
  -- 3b: p < η v
  (∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), W3 x F s t →
      (sdOf x).p < (1 - (sdOf x).lam) * (sdOf x).v → Gen.SplitAny F) ∧
  -- 3b: p >= η v, V = 0, e <= q
  (∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), W3 x F s t →
      A101.V3 x F = 0 → oblX2 x 5 ≤ oblX2 x 3 → Gen.SplitAny F)

theorem resRefl7_of (h : ResRefl8) : A101.ResRefl7 :=
  ⟨A113f.claim1_113, A113b.claim2_113, h.1, h.2,
    fun x F _ _ c hV hz34 hz hN => A101.claim5_full_101h (x := x) (F := F) h.1 c hV hz34 hz hN⟩

end Minimality.A113L
