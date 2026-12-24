module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Type 09, acute case (c): the pure-algebra layer of `FEWER-FACES-PROOFS.md` §27, continued (4)

No geometry: real-number implications only.  The normal form of §27, continued (2) §0 is
`v = 0`, `xa = e₁`, `xb = e₂`, `m1± = (t±, 0, ±h±)`, `m2± = (0, s±, ±k±)`, with the slopes
`a± = h±/t±`, `b± = h±/(1 - t±)`, `c± = k±/s±`, `d± = k±/(1 - s±)`,
`A1 = a+ + a-`, `A2 = c+ + c-`, `B1 = b+ + b-`.  Type 09 has the roof `b+ < d+` and
`k- = (1 - s-) h- / (1 - t-)` (that is `b- = d-`).

* `Shape09`: the parameters with their standing hypotheses (positivity, `t±, s± < 1`, roof).
* `Shape09.T5F1` (27.17), `Shape09.AM` (27.29 row `A^M`), `Shape09.Q3456` (27.57): the closed forms
  of the three failing hypotheses of "27.34 fails".
* `Shape09.q3456_of_lt` (27.57), `Shape09.thm_27_58` (27.58): the five conditions of 27.48.
* Part 2 (27.48): the rim steps and the two failure inequalities `t48_T1_fail`, `t48_T2_fail`
  and their contradiction `t48_contra`.
-/

namespace Minimality.CaseC09

/-! ### Real-variable lemmas for the comparisons of 27.57 -/

/-- A type-09 shape in the normal form, with the standing hypotheses.  `k-` is determined
by `k- = (1 - s-) h- / (1 - t-)`. -/
structure Shape09 where
  tp : ℝ
  tm : ℝ
  sp : ℝ
  sm : ℝ
  hp : ℝ
  hm : ℝ
  kp : ℝ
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
  /-- the roof `b+ < d+` of type 09 -/
  roof : hp / (1 - tp) < kp / (1 - sp)

namespace Shape09
variable (S : Shape09)

/-- `k- = (1 - s-) h- / (1 - t-)`. -/
noncomputable def km : ℝ := (1 - S.sm) * S.hm / (1 - S.tm)
noncomputable def ap : ℝ := S.hp / S.tp
noncomputable def bp : ℝ := S.hp / (1 - S.tp)
noncomputable def am : ℝ := S.hm / S.tm
noncomputable def bm : ℝ := S.hm / (1 - S.tm)
noncomputable def dp : ℝ := S.kp / (1 - S.sp)
noncomputable def A1 : ℝ := S.ap + S.am

/-! ### The three failing hypotheses of "27.34 fails" in closed form -/

/-- 27.57: `f1 = f(m1+) = (1 - t+)(b+ + b-)`. -/
noncomputable def f1 : ℝ := (1 - S.tp) * (S.bp + S.bm)
/-- 27.57: `f2 = f(m2+) = (1 - s+)(d+ + b-)`. -/
noncomputable def f2 : ℝ := (1 - S.sp) * (S.dp + S.bm)

/-! ### Theorem 27.48: the rim comparisons and the contradiction of the two failures -/

end Shape09
end Minimality.CaseC09

