module

public import Minimality.A101
public import Minimality.A113L
public import Minimality.A114j

@[expose] public section

set_option autoImplicit false

namespace Minimality.A114L

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83 Minimality.A101

/-- the one claim of `A113L.ResRefl8` still open after A114 (claim 3: `p < η v`) -/
def ResRefl9 : Prop :=
  (∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), W3 x F s t →
      (sdOf x).p < (1 - (sdOf x).lam) * (sdOf x).v → Gen.SplitAny F)

theorem resRefl8_of (h : ResRefl9) : A113L.ResRefl8 :=
  ⟨h, fun _ _ _ _ c hV he => A114j.claim4_114 c hV he⟩

end Minimality.A114L
