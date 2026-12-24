module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Type 20, acute case (c): the shape parameters (`FEWER-FACES-PROOFS.md` §27, continued (6))

The normal form of §27, continued (2) §0 for type 20, labels
`(v, xa, m1+, m1-, xb, m2+, m2-) = (5, 1, 0, 3, 6, 2, 4)` of the faces
`0135, 016, 025, 026, 134, 146, 2456, 345`:
`v = 0`, `xa = e₁`, `xb = e₂`, `m1± = (t±, 0, ±h±)`, `m2± = (0, s±, ±k±)`, with the slopes
`a± = h±/t±`, `b± = h±/(1 - t±)`, `c± = k±/s±`, `d± = k±/(1 - s±)`,
`A1 = a+ + a-`, `A2 = c+ + c-`, `B1 = b+ + b-`.  Type 20 has the roofs `d+ < b+` (upper) and `b- < d-` (lower).
-/

namespace Minimality.CaseC20

/-- A type-20 shape in the normal form, with the standing hypotheses. -/
structure Shape20 where
  tp : ℝ
  tm : ℝ
  sp : ℝ
  sm : ℝ
  hp : ℝ
  hm : ℝ
  kp : ℝ
  km : ℝ
  tp_pos : 0 < tp
  tp_lt : tp < 1
  tm_pos : 0 < tm
  tm_lt : tm < 1
  sp_pos : 0 < sp
  sp_lt : sp < 1
  sm_pos : 0 < sm
  sm_lt : sm < 1
  hp_pos : 0 < hp
  hm_pos : 0 < hm
  kp_pos : 0 < kp
  km_pos : 0 < km
  /-- the upper roof `d+ < b+` -/
  roof_p : kp / (1 - sp) < hp / (1 - tp)
  /-- the lower roof `b- < d-` -/
  roof_m : hm / (1 - tm) < km / (1 - sm)

namespace Shape20
variable (S : Shape20)

end Shape20

end Minimality.CaseC20

end
