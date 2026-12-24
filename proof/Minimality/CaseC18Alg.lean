module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Type 18, acute case (c): the shape parameters (`FEWER-FACES-PROOFS.md` §27, continued (4))

The normal form of §27, continued (2) §0 for type 18, labels
`(v, xa, m1+, m1-, xb, m2+, m2-) = (5, 3, 0, 6, 4, 1, 2)`:
`v = 0`, `xa = e₁`, `xb = e₂`, `m1± = (t±, 0, ±h±)`, `m2± = (0, s±, ±k±)`, with the slopes
`a± = h±/t±`, `b± = h±/(1 - t±)`, `c± = k±/s±`, `d± = k±/(1 - s±)`,
`A1 = a+ + a-`, `A2 = c+ + c-`, `B1 = b+ + b-`.  Type 18 has both roofs `d± < b±`.
-/

namespace Minimality.CaseC18

/-- A type-18 shape in the normal form, with the standing hypotheses. -/
structure Shape18 where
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
  /-- the lower roof `d- < b-` -/
  roof_m : km / (1 - sm) < hm / (1 - tm)

namespace Shape18
variable (S : Shape18)

end Shape18

end Minimality.CaseC18

end
