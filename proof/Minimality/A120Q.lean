module

public import Minimality.A120M
public import Minimality.A120N

@[expose] public section

set_option autoImplicit false

namespace Minimality.A120Q

section Geo

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46 Minimality.A88 Minimality.A65 Minimality.A95 Minimality.T24.ViewGen
open Minimality.A97 Minimality.A66 Minimality.A99
open Minimality.A103 Minimality.A103c Minimality.A103e

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- guard `k > j`, `q < e` (`p < 1`, `B5 <= 0`, strict A108 comparison): closed unconditionally. -/
theorem guard_q_lt_e_closed (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) (hkk : Gm x 1 2 < Gm x 0 2)
    (hB5 : B5x x ≤ 0) (hqe : Yf x 3 1 < Yf x 5 1)
    (hA108 : Yf x 5 1 * (Gm x 1 1 - Gm x 0 1) < Yf x 5 0 * (Gm x 0 0 - Gm x 0 1)) : False :=
  A120N.guard_q_lt_e_120 c hp1 hkk hB5 hqe hA108 (A120M.h10_of_ctx c hp1 hkk hB5 hqe hA108)

end Geo

end Minimality.A120Q
