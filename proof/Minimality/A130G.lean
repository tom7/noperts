module

public import Minimality.A108L
public import Minimality.A120Q
public import Minimality.A126L

@[expose] public section

set_option autoImplicit false

/-!
# Guard leaf closed (`A103e.GuardRes7`)

The remaining guard branch `k > j` (`Gm x 1 2 < Gm x 0 2`): strict A108 comparison `A108L.a108_kj`
(Astra A108, split on rim 12536), then `e <= q` by `A117N.guard_eq_le_117` (Astra A117 sec. 2, and A126 for
the special position `e = q = 1`) and `q < e` by `A120Q.guard_q_lt_e_closed` (F1 closer, Astra A119/A120).
`k >= j` holds on the guard by `A97.kj_of_guard`; `k = j` and `i = j = 0` are excluded by `GuardRes7`'s hypotheses.
-/

namespace Minimality.A130G

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46 Minimality.A88 Minimality.A65 Minimality.A95 Minimality.T24.ViewGen
open Minimality.A97 Minimality.A66 Minimality.A99
open Minimality.A103 Minimality.A103c Minimality.A103e

/-- The guard leaf `A103e.GuardRes7` holds (Astra A108, A117, A119, A120, A126). -/
theorem guardRes7_closed : Minimality.A103e.GuardRes7 := by
  intro x F s t hCR hq hr hR hP5 e3 e4 hP4 hJ huv oA oB hJ' ht1 hr1 hG hB hτ hp1 _hk hkj _hij
  have c : Ctx F s t := ⟨hCR, hq, hr, hR, hP5, e3, e4, hP4, hJ, huv, oA, oB, hJ', ht1, hr1, hG⟩
  have hkk : Gm x 1 2 < Gm x 0 2 := lt_of_le_of_ne (Minimality.A97.kj_of_guard F hCR hq hr e3 hJ) hkj
  have hA := Minimality.A108L.a108_kj c hp1 hkk
  rcases le_or_gt (Yf x 5 1) (Yf x 3 1) with h | h
  · exact Minimality.A117N.guard_eq_le_117 c hp1 hkk hB h hA
  · exact Minimality.A120Q.guard_q_lt_e_closed c hp1 hkk hB h hA

end Minimality.A130G
